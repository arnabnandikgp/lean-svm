import Examples.CheckedDepositEq
import LeanSVM.Verify.CpiSafeSpl
import LeanSVM.Verify.CpiSafeAttr
import LeanSVM.Verify.CheckedTransfer

/-! The checked transfer never relies on a hidden word of the caller's stack.
The argument is made from the actual serialized slots, including the failed
parses. No assumption of CPI success is needed for the guard theorem. -/
set_option autoImplicit false
namespace Examples.CheckedDeposit
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.LowerStackCell
open LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.CpiSafeParse LeanSVM.Verify.CpiSafeEntry
open LeanSVM.Verify.CpiSafePda LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.VerifiedCpiHandler

private theorem next_quiet (a : AccountView) : Quiet (AccountView.nextCursor a) := by
  unfold AccountView.nextCursor
  refine Quiet.bind (fun _ _ _ => rfl) fun d => ?_
  split
  · exact Quiet.bind (loadU64_quiet _) fun _ => Quiet.pure _
  · exact Quiet.pure _

private theorem skip_quiet (a : AccountView) (n : UInt64) : Quiet (Input.skipAccounts a n) := by
  rw [Input.skipAccounts]
  split
  · exact Quiet.pure _
  · exact Quiet.bind (next_quiet _) fun b => skip_quiet b (n - 1)
termination_by n.toNat
decreasing_by
  have nz : n ≠ 0 := by assumption
  have pos : n.toNat ≠ 0 := fun h => nz (UInt64.toNat_inj.mp h)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_one]; omega)),
    UInt64.toNat_one]
  omega

private theorem parse_quiet (p : Ptr) : Quiet (Input.parseStrict5 p) := by
  have parse : Quiet (Input.parse5 p) := by
    unfold Input.parse5
    exact Quiet.bind (loadU64_quiet _) fun _ => Quiet.bind (require_quiet _ _) fun _ =>
      Quiet.bind (next_quiet _) fun _ => Quiet.bind (next_quiet _) fun _ =>
      Quiet.bind (next_quiet _) fun _ => Quiet.bind (next_quiet _) fun _ =>
      Quiet.bind (next_quiet _) fun _ => Quiet.bind (skip_quiet _ _) fun _ =>
      Quiet.bind (loadU64_quiet _) fun _ => Quiet.pure _
  have nd (a : Ptr) : Quiet (AccountView.requireNonDup a) :=
    Quiet.bind (fun _ _ _ => rfl) fun _ => require_quiet _ _
  unfold Input.parseStrict5
  refine Quiet.bind parse fun ⟨_, _, _, _, _, _, _⟩ => ?_
  exact Quiet.bind (nd _) fun _ => Quiet.bind (nd _) fun _ => Quiet.bind (nd _) fun _ =>
    Quiet.bind (nd _) fun _ => Quiet.bind (nd _) fun _ => Quiet.pure _

private def payment : SplTransferCall (Fin 5) UInt64 Unit where
  tokProg := 4
  src := 0
  mint := 1
  dst := 2
  auth := .signer 3
  amount := fun a _ => a
  decimals := fun _ => 6
  programs := .classic

private theorem unchanged {b : Bool} {e : UInt64} {s t : SvmState} {u : Unit}
    (h : SolanaM.require b e s = .ok u t) : t = s := by
  cases b <;> cases h
  rfl

set_option maxHeartbeats 1200000 in
@[calls_clear_lemma]
theorem entry_runsSame : RunsSameGuarded (fun _ => Seen cpiPriv) entry := by
  intro x s contract _ _
  obtain ⟨specs, len, valid, slots⟩ := contract.callerSlotsValid
  rw [contract.ptrEq] at valid slots
  have sp : s.stackSp = stackCell :=
    (congrArg (fun h => h.stackSp) contract.inputRep.2.symm).trans
      (stackStart_of contract.inputRep.2 contract.modelStackStart)
  change Same (Seen cpiPriv) (entry ACC_MEM_LO) s
  unfold entry
  refine quiet_bind (loadU64_quiet _) fun _ t read _ => ?_
  cases read
  refine quiet_bind (require_quiet _ _) fun _ t ok _ => ?_
  obtain rfl := unchanged ok
  refine quiet_bind (parse_quiet _) fun ⟨src, mint, dst, owner, token, ix, pid⟩ t run _ => ?_
  obtain ⟨rfl, enough, rfl, rfl, rfl, rfl, rfl, rfl, rfl, n0, n1, n2, n3, n4⟩ :=
    valid.parseStrict5_ok run
  refine quiet_bind (require_quiet _ _) fun _ t ok _ => ?_
  obtain rfl := unchanged ok
  refine quiet_bind (loadU64_quiet _) fun a t read _ => ?_
  cases read
  refine quiet_bind (require_quiet _ _) fun _ t ok _ => ?_
  obtain rfl := unchanged ok
  have fresh (i : Fin 5) : dupAt specs i.val = false := by
    have hi : i.val < specs.length := by omega
    simp only [dupAt, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    match i with
    | ⟨0, _⟩ => exact n0
    | ⟨1, _⟩ => exact n1
    | ⟨2, _⟩ => exact n2
    | ⟨3, _⟩ => exact n3
    | ⟨4, _⟩ => exact n4
  let p := parsedCursor specs len 5
  have records : t.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs :=
    (congrArg (fun h => h.callerSlots) contract.inputRep.2.symm).trans slots
  have standing : Standing stackCell p t := by
    refine ⟨⟨fun cs inside => ?_, fun a inside => ?_, fun a ha b hb => ?_⟩, sp⟩
    · rw [records] at inside
      exact slot_of_valid valid cs inside
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 inside
      exact (parsed_account valid (k := i.val) (by omega) (fresh i) records).1
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      exact parsed_apart valid (i := i.val) (j := j.val) (by omega) (by omega) (fresh i) (fresh j) records
  have room : MathSpecs.StackRoom t 376 := by
    unfold MathSpecs.StackRoom
    rw [sp]
    decide
  unfold Same
  rw [checked_eq _ (show MathSpecs.StackRoom { t with cpiHandler := guardHandler (Seen cpiPriv) t.cpiHandler } 376 from room),
      checked_eq t room]
  exact spl_guarded (C := Seen cpiPriv) (fun _ _ h => h) payment (top := stackCell)
    (Nat.le_refl _) (by decide) (t.readU64 (ixPtrOf specs)) () p t standing

end Examples.CheckedDeposit
