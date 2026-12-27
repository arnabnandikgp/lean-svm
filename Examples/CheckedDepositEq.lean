import Examples.CheckedDeposit
import LeanSVM.Verify.MemBytes
import LeanSVM.Verify.MathSpecs

/-! Extensional equality with the shared SPL helper, including the scratch
bytes, all host observations and every error branch. -/
set_option autoImplicit false
namespace Examples.CheckedDeposit
open LeanSVM LeanSVM.Verify

private def staged (s : SvmState) (p source mint dest authority : Ptr) : SvmState :=
  (((({ s with stackSp := p } : SvmState).writeU64 (p + 0) source).writeU64
    (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority

private theorem read_staged (s : SvmState) (p a b c d : Ptr) (top : p.toNat + 32 < 2 ^ 64) :
    let u := staged s p a b c d
    u.readU64 (p + 0) = a ∧ u.readU64 (p + 8) = b ∧ u.readU64 (p + 16) = c ∧ u.readU64 (p + 24) = d := by
  have off (i : UInt64) (small : i.toNat ≤ 24) : (p + i).toNat = p.toNat + i.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have p0 : (p + 0).toNat = p.toNat := by rw [UInt64.add_zero]
  have p8 : (p + 8).toNat = p.toNat + 8 := off 8 (by decide)
  have p16 : (p + 16).toNat = p.toNat + 16 := off 16 (by decide)
  have p24 : (p + 24).toNat = p.toNat + 24 := off 24 (by decide)
  have skip := MemBytes.readU64_writeU64_disj
  dsimp only [staged]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [skip _ _ _ _ (by omega) (by omega) (by omega), skip _ _ _ _ (by omega) (by omega) (by omega),
      skip _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU64_self]
  · rw [skip _ _ _ _ (by omega) (by omega) (by omega), skip _ _ _ _ (by omega) (by omega) (by omega),
      MemBytes.readU64_writeU64_self]
  · rw [skip _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU64_self]
  · rw [MemBytes.readU64_writeU64_self]

private def fromTable (p : Ptr) (k : Ptr → Ptr → Ptr → Ptr → SolanaM Unit) : SolanaM Unit := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  k a b c d

private def prepare (a b c d : Ptr) (next : Ptr → SolanaM Unit) : SolanaM Unit := do
  let p ← stackAlloc 32
  storeU64 p 0 a
  storeU64 p 8 b
  storeU64 p 16 c
  storeU64 p 24 d
  next p

private theorem prepared (s : SvmState) (a b c d : Ptr) (next : Ptr → SolanaM Unit) :
    prepare a b c d next s = next (s.stackSp - 32) (staged s (s.stackSp - 32) a b c d) := by
  simp only [prepare, stackAlloc, rawStackAlloc, show ((32 + 7 : UInt64) &&& 0xfffffffffffffff8) = 32 from by decide,
    storeU64, rawStoreU64, Bind.bind, SolanaM.bind, staged]

private theorem staged_issue (token a b c d : AccountView) (amt : UInt64) (dec : UInt8) :
    direct token a b c d amt dec =
      prepare a b c d (fun _ => issue token a b c d amt dec) := rfl

private theorem staged_table (token a b c d : AccountView) (amt : UInt64) (dec : UInt8) :
    CPI.tokenTransferChecked token a b c d amt dec =
      prepare a b c d (fun p => fromTable p (fun i j u v => issue token i j u v amt dec)) := rfl

private theorem issue_from_reads (t : SvmState) (p : Ptr) (k : Ptr → Ptr → Ptr → Ptr → SolanaM Unit) :
    fromTable p k t =
      k (t.readU64 (p + 0)) (t.readU64 (p + 8)) (t.readU64 (p + 16)) (t.readU64 (p + 24)) t := rfl

private theorem prepared_eq (s : SvmState) (room : MathSpecs.StackRoom s 376)
    (a b c d : Ptr) (k : Ptr → Ptr → Ptr → Ptr → SolanaM Unit) :
    prepare a b c d (fun _ => k a b c d) s =
      prepare a b c d (fun p => fromTable p k) s := by
  let p := s.stackSp - 32
  have top : p.toNat + 32 < 2 ^ 64 := by
    have low := room.1
    have n : (32 : UInt64).toNat = 32 := rfl
    unfold p
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), n]
    have := s.stackSp.toNat_lt
    omega
  let t := staged s p a b c d
  have h : t.readU64 (p + 0) = a ∧ t.readU64 (p + 8) = b ∧ t.readU64 (p + 16) = c ∧
      t.readU64 (p + 24) = d := read_staged s p a b c d top
  rw [prepared, prepared, issue_from_reads, h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem direct_eq (s : SvmState) (room : MathSpecs.StackRoom s 376)
    (token a b c d : AccountView) (amount : UInt64) (decimals : UInt8) :
    direct token a b c d amount decimals s =
      CPI.tokenTransferChecked token a b c d amount decimals s := by
  rw [staged_issue, staged_table]
  exact prepared_eq s room a b c d (fun i j u v => issue token i j u v amount decimals)

theorem checked_eq (s : SvmState) (room : MathSpecs.StackRoom s 376)
    (token a b c d : AccountView) (amount : UInt64) (decimals : UInt8) :
    (CPI.checkTokenProg token >>= fun _ => direct token a b c d amount decimals) s =
      (CPI.checkTokenProg token >>= fun _ => CPI.tokenTransferChecked token a b c d amount decimals) s := by
  simp only [Bind.bind, SolanaM.bind]
  cases check : CPI.checkTokenProg token s with
  | err => rfl
  | ok result t =>
    cases result
    have same := (CPI.checkTokenProg_sound _ _ _ check).1
    subst t
    exact direct_eq s room _ _ _ _ _ _ _

end Examples.CheckedDeposit
