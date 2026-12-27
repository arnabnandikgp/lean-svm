import Examples.VaultTransferTable

/-! Decode the exact four signer slices at the instant of the SPL call.
The 344-byte inner scratch frame is allowed to change arbitrarily. -/
set_option autoImplicit false
namespace Examples.VaultTransfer
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt

/-- The first eight bytes spell "vault_au". The next word starts with "th"
and carries domain LE16, shard LE16 and bump in that order. -/
def seedBytes (cfg : UInt64) : List UInt8 :=
  u64ToLeBytes 0x75615f746c756176 ++
    (u64ToLeBytes (0x6874 ||| (cfg <<< (16 : UInt64)))).take 7

example : seedBytes 0xff56781234 =
    [118,97,117,108,116,95,97,117,116,104,0x34,0x12,0x78,0x56,0xff] := by decide

private theorem shift (p : Ptr) (o i : Nat) (l : List UInt64) (s : SvmState) :
    writeU64Table (p + UInt64.ofNat o) i l s = writeU64Table p (o + i) l s := by
  induction l generalizing i s with
  | nil => rfl
  | cons v vs ih =>
    rw [writeU64Table, writeU64Table, ih, UInt64.add_assoc, ← UInt64.ofNat_add, Nat.add_assoc]

private theorem payload_eq (u : SvmState) (p cfg : Ptr)
    (a : u.readU64 (p + 32) = 0x75615f746c756176)
    (b : u.readU64 (p + 40) = (0x6874 ||| (cfg <<< (16 : UInt64)))) :
    FourSeedTable.payload u (p + 32) 10 (p + 42) 2 (p + 44) 2 (p + 46) 1 = seedBytes cfg := by
  unfold seedBytes
  rw [← a, ← b, ← memReadU64_eq_readU64, ← memReadU64_eq_readU64,
    ← memReadBytes_8_eq_u64ToLeBytes, ← memReadBytes_8_eq_u64ToLeBytes]
  change memReadBytes u.mem (p + 32) 10 ++ (memReadBytes u.mem (p + 42) 2 ++
    (memReadBytes u.mem (p + 44) 2 ++ (memReadBytes u.mem (p + 46) 1 ++ []))) = _
  simp only [memReadBytes, UInt64.add_assoc, UInt64.reduceAdd, List.cons_append, List.nil_append]
  rfl

theorem decode {s u : SvmState} {p a b c d cfg : Ptr} (fit : p.toNat + 128 ≤ 2 ^ 64)
    (same : ∀ x : Ptr, p.toNat ≤ x.toNat → u.mem x = (staged s p a b c d cfg).mem x) :
    u.readU64 (p + 112) = p + 48 ∧ u.readU64 (p + 112 + 8) = 4 ∧
    decodeSignerSeedGroup u.mem (p + 48) 4 = some (seedBytes cfg) := by
  let init := writeU64Table p 0 (prefixWords a b c d cfg) s
  have at48 : (p + 48).toNat = p.toNat + 48 := u64_add_ofNat_toNat_noWrap (k := 48) (by omega)
  have live (i : Nat) (h : i < 128) : p + UInt64.ofNat i ≠ 0 ∨ i = 0 := by
    have hi := u64_add_ofNat_toNat_noWrap (a := p) (k := i) (by omega)
    by_cases e : p + UInt64.ofNat i = 0
    · rw [e, UInt64.toNat_zero] at hi
      exact Or.inr (by omega)
    exact Or.inl e
  have view : FourSeedTable.staged init (p + 48) (p + 32) 10 (p + 42) 2 (p + 44) 2 (p + 46) 1 =
      staged s p a b c d cfg := by
    exact shift p 48 0 (desc p) init
  have keep (x : Ptr) (h : p.toNat ≤ x.toNat) (hi : x.toNat + 8 ≤ 2 ^ 64) :
      u.readU64 x = (staged s p a b c d cfg).readU64 x :=
    DslPdaExt.readU64_congr hi (fun y lo _ => same y (by omega))
  have get := writeU64Table_get p 0 (prefixWords a b c d cfg ++ desc p) s
  have at32 : (p + 32).toNat = p.toNat + 32 := u64_add_ofNat_toNat_noWrap (k := 32) (by omega)
  have at40 : (p + 40).toNat = p.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have bytes := payload_eq u p cfg
    ((keep (p + 32) (by omega) (by omega)).trans (get 4 (by change _ < 16; decide) fit))
    ((keep (p + 40) (by omega) (by omega)).trans (get 5 (by change _ < 16; decide) fit))
  have decoded := FourSeedTable.decode init u (p + 48) (p + 32) 10 (p + 42) 2 (p + 44) 2 (p + 46) 1
    (by omega) ⟨by decide, fun _ => (live 32 (by decide)).resolve_right (by decide)⟩
    ⟨by decide, fun _ => (live 42 (by decide)).resolve_right (by decide)⟩
    ⟨by decide, fun _ => (live 44 (by decide)).resolve_right (by decide)⟩
    ⟨by decide, fun _ => (live 46 (by decide)).resolve_right (by decide)⟩ (by
      intro i h
      rw [view]
      have hi := u64_add_ofNat_toNat_noWrap (a := p + 48) (k := 8 * i) (by omega)
      exact keep _ (by omega) (by omega))
  rw [bytes, UInt64.add_assoc p 48 64] at decoded
  exact decoded

private theorem signer_key {u : SvmState} {group key table : Ptr} {program bytes : List UInt8}
    (a : u.readU64 group = table) (b : u.readU64 (group + 8) = 4)
    (decoded : decodeSignerSeedGroup u.mem table 4 = some bytes)
    (signed : cpiSignedBySeeds u.mem program key group 1 = true) :
    pdaDerive bytes program = memReadBytes u.mem key 32 ∧
      Ed25519.isOffCurveBytes (pdaDerive bytes program) = true := by
  unfold cpiSignedBySeeds at signed
  split at signed
  · contradiction
  change cpiSignedBySeedsLoop u.mem program key group (0 + 1) = true at signed
  rw [cpiSignedBySeedsLoop, cpiSignedBySeedsLoop, Bool.or_false] at signed
  simp only [memReadU64_eq_readU64, a, b] at signed
  split at signed
  · contradiction
  rw [show (4 : UInt64).toNat = 4 by rfl, decoded] at signed
  exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp signed).1, (Bool.and_eq_true_iff.mp signed).2⟩

def Authorized (s : SvmState) (auth cfg : Ptr) : Prop :=
  let address := pdaDerive (seedBytes cfg) s.callerProgramId
  address = memReadBytes s.mem (AccountView.keyPtr auth) 32 ∧ Ed25519.isOffCurveBytes address = true

theorem authorized {s u : SvmState} {p a b c d cfg : Ptr}
    (lo : 344 ≤ p.toNat) (top : p.toNat + 128 ≤ STACK_MEM_HI.toNat)
    (keyLo : ACC_MEM_LO.toNat ≤ d.toNat) (keyHi : d.toNat + 88 < 2 ^ 64)
    (same : ∀ x : Ptr, ¬ inSpanNat (p - 344) 344 x →
      u.mem x = (staged {s with stackSp := p} p a b c d cfg).mem x)
    (signed : cpiSignedBySeeds u.mem s.callerProgramId (AccountView.keyPtr d) (p + 112)
      (if p + 112 == 0 then 0 else 1) = true) : Authorized s d cfg := by
  have upper : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have low := ACC_MEM_LO.toNat_lt
  have fit : p.toNat + 128 ≤ 2 ^ 64 := by omega
  have hn : (p + 112).toNat = p.toNat + 112 := u64_add_ofNat_toNat_noWrap (k := 112) (by omega)
  have nz : p + 112 ≠ 0 := by intro h; rw [h, UInt64.toNat_zero] at hn; omega
  simp only [beq_eq_false_iff_ne.mpr nz, Bool.false_eq_true, ↓reduceIte] at signed
  have below : (p - 344).toNat = p.toNat - 344 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr lo)
  have keep := fun (x : Ptr) (hx : p.toNat ≤ x.toNat) => same x (by unfold inSpanNat; omega)
  obtain ⟨ptr, count, data⟩ := decode fit keep
  obtain ⟨addr, off⟩ := signer_key ptr count data signed
  refine ⟨addr.trans (memReadBytes_congr 32 fun i hi => ?_), off⟩
  have hk : (AccountView.keyPtr d).toNat = d.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have ii := u64_add_ofNat_toNat_noWrap (a := AccountView.keyPtr d) (k := i) (by omega)
  exact (keep _ (by omega)).trans (stage_out _ _ _ _ _ _ _ fit _ (by omega))

end Examples.VaultTransfer
