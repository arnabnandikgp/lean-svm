import Examples.VaultTransfer
import LeanSVM.Verify.FourSeedTable
import LeanSVM.Verify.CpiSafeSeeds
import LeanSVM.Verify.SplTokenSpecs

/-! The whole 128-byte prelude: account views, payload words and four
pointer/length pairs followed by one signer group. -/
set_option autoImplicit false
namespace Examples.VaultTransfer
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.CpiSafeSeeds
open LeanSVM.Compiler LeanSVM.Compiler.CpiSafe LeanSVM.Compiler.LowerStackCell
open LeanSVM.Compiler.CompileProofs

def prefixWords (a b c d cfg : UInt64) : List UInt64 :=
  [a, b, c, d, 0x75615f746c756176, 0x6874 ||| (cfg <<< (16 : UInt64))]

def desc (p : Ptr) : List UInt64 :=
  [p + 32, 10, p + 42, 2, p + 44, 2, p + 46, 1, p + 48, 4]

def staged (s : SvmState) (p a b c d cfg : Ptr) : SvmState :=
  writeU64Table p 0 (prefixWords a b c d cfg ++ desc p) s

theorem stage_eq (s : SvmState) (p a b c d cfg : Ptr) :
    stage p a b c d cfg s = .ok (p + 112) (staged s p a b c d cfg) := by
  unfold stage CPI.writePdaSignerSeeds4
  simp only [storeU64, Bind.bind, SolanaM.bind, rawStoreU64, Pure.pure, SolanaM.pure, UInt64.add_assoc,
    UInt64.reduceAdd, staged, prefixWords, desc, List.cons_append, List.nil_append, writeU64Table]
  rfl

theorem stage_out (s : SvmState) (p a b c d cfg : Ptr) (fit : p.toNat + 128 ≤ 2 ^ 64)
    (x : Ptr) (outside : p.toNat + 128 ≤ x.toNat) :
    (staged s p a b c d cfg).mem x = s.mem x :=
  writeU64Table_out p 0 _ s x fit (.inr outside)

theorem stage_reads (s : SvmState) (p a b c d cfg : Ptr) (fit : p.toNat + 128 ≤ 2 ^ 64) :
    let t := staged s p a b c d cfg
    t.readU64 (p + 0) = a ∧ t.readU64 (p + 8) = b ∧ t.readU64 (p + 16) = c ∧ t.readU64 (p + 24) = d := by
  have h := writeU64Table_get p 0 (prefixWords a b c d cfg ++ desc p) s
  exact ⟨h 0 (by change _ < 16; decide) fit, h 1 (by change _ < 16; decide) fit, h 2 (by change _ < 16; decide) fit, h 3 (by change _ < 16; decide) fit⟩

theorem stage_meta (s : SvmState) (p a b c d cfg : Ptr) :
    let t := staged s p a b c d cfg
    t.stackSp = s.stackSp ∧ t.callerSlots = s.callerSlots ∧ t.cpiHandler = s.cpiHandler ∧
    t.callerProgramId = s.callerProgramId ∧ t.slot = s.slot ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges := by
  have keep : ∀ (off : Nat) (ws : List UInt64) (u : SvmState),
      let t := writeU64Table p off ws u
      t.stackSp = u.stackSp ∧ t.callerSlots = u.callerSlots ∧ t.cpiHandler = u.cpiHandler ∧
      t.callerProgramId = u.callerProgramId ∧ t.slot = u.slot ∧ t.callerSlotPrivileges = u.callerSlotPrivileges := by
    intro off ws
    induction ws generalizing off with
    | nil => exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons w rest ih => exact fun u => ih (off + 8) (u.writeU64 (p + UInt64.ofNat off) w)
  exact keep 0 _ s

theorem kept (s : SvmState) (p a b c d cfg : Ptr)
    (floor : AllocBound.frameTop callDepthCpi ≤ p.toNat) (top : p.toNat + 128 ≤ stackCell.toNat) :
    SeedsKept p (staged s p a b c d cfg).mem (p + 112) 1 := by
  have cell : stackCell.toNat + 8 < 2 ^ 64 := by decide
  have at32 : (p + 32).toNat = p.toNat + 32 := u64_add_ofNat_toNat_noWrap (k := 32) (by omega)
  have at42 : (p + 42).toNat = p.toNat + 42 := u64_add_ofNat_toNat_noWrap (k := 42) (by omega)
  have at44 : (p + 44).toNat = p.toNat + 44 := u64_add_ofNat_toNat_noWrap (k := 44) (by omega)
  have at46 : (p + 46).toNat = p.toNat + 46 := u64_add_ofNat_toNat_noWrap (k := 46) (by omega)
  refine words_kept p 48 (by decide) (writeU64Table p 0 (prefixWords a b c d cfg) s)
    [(p + 32, 10), (p + 42, 2), (p + 44, 2), (p + 46, 1)] (desc p) 4 rfl rfl (by decide)
    floor (by change p.toNat + 48 + 8 * 10 ≤ _; omega) (fun i h => ?_) rfl rfl (fun e h => ?_)
  · match i, h with
    | 0, _ => exact ⟨rfl, rfl⟩
    | 1, _ => exact ⟨rfl, rfl⟩
    | 2, _ => exact ⟨rfl, rfl⟩
    | 3, _ => exact ⟨rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact shown_stack (by decide) (by omega) (by change (p + 32).toNat + 10 ≤ _; omega)
    · exact shown_stack (by decide) (by omega) (by change (p + 42).toNat + 2 ≤ _; omega)
    · exact shown_stack (by decide) (by omega) (by change (p + 44).toNat + 2 ≤ _; omega)
    · exact shown_stack (by decide) (by omega) (by change (p + 46).toNat + 1 ≤ _; omega)

private def readFour (p : Ptr) (k : Ptr → Ptr → Ptr → Ptr → SolanaM Unit) : SolanaM Unit := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  k a b c d

private theorem readFour_run (t : SvmState) (p : Ptr) (k : Ptr → Ptr → Ptr → Ptr → SolanaM Unit) :
    readFour p k t = k (t.readU64 (p + 0)) (t.readU64 (p + 8)) (t.readU64 (p + 16)) (t.readU64 (p + 24)) t := rfl

theorem issue_eq (t : SvmState) (p tok a b c d amount group : Ptr)
    (r0 : t.readU64 (p + 0) = a) (r1 : t.readU64 (p + 8) = b)
    (r2 : t.readU64 (p + 16) = c) (r3 : t.readU64 (p + 24) = d) :
    issue tok a b c d amount 6 group t = SplTokenSpecs.mirrorExecTransferChecked tok p amount 6 group t := by
  have same : SplTokenSpecs.mirrorExecTransferChecked tok p amount 6 group =
      readFour p (fun i j u v => issue tok i j u v amount 6 group) := rfl
  rw [same, readFour_run, r0, r1, r2, r3]

end Examples.VaultTransfer
