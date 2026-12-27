import Examples.CheckedDepositProof
import Examples.VaultTransferTable

/-! A guard on CPI visibility leaves the entire entry unchanged on the
serialized input contract. This includes failed checks and CPI refusals. -/
set_option autoImplicit false
namespace Examples.VaultTransfer
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.LowerStackCell
open LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.CpiSafeParse LeanSVM.Verify.CpiSafeEntry
open LeanSVM.Verify.CpiSafePda LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.VerifiedCpiHandler

open LeanSVM.Verify.CpiSafeRaw LeanSVM.Verify.CpiSafeSeeds LeanSVM.Compiler.CompileProofs

private theorem stage_quiet (p a b c d cfg : Ptr) : Quiet (stage p a b c d cfg) := by
  unfold stage CPI.writePdaSignerSeeds4
  repeat' refine Quiet.bind (storeU64_quiet _ _ _) fun _ => ?_
  exact Quiet.pure _

private theorem target_quiet (d a : Ptr) : Quiet (target d a) := by
  unfold target
  refine Quiet.bind (fun _ _ _ => rfl) fun _ => ?_
  exact Quiet.bind (loadU64_quiet _) fun _ => Quiet.bind (loadU64_quiet _) fun _ =>
    Quiet.bind (loadU64_quiet _) fun _ => Quiet.bind (loadU64_quiet _) fun _ => require_quiet _ _

theorem target_same {s t : SvmState} {d a : Ptr} {r : Unit} (h : target d a s = .ok r t) :
    t = s := by
  simp only [target, Bind.bind, SolanaM.bind, rawLoadU8, loadU64, rawLoadU64] at h
  exact CheckedDeposit.unchanged h

private theorem token_quiet (token : Ptr) : Quiet (CPI.checkTokenProg token) := by
  unfold CPI.checkTokenProg loadU64
  exact Quiet.bind (loadU64_quiet _) fun _ => Quiet.bind (loadU64_quiet _) fun _ =>
    Quiet.bind (loadU64_quiet _) fun _ => Quiet.bind (loadU64_quiet _) fun _ => require_quiet _ _

set_option maxHeartbeats 1200000 in
private theorem issue_same [GuardCode] {accs : List AccountView} {t : SvmState} {tok a b c d amount p : Ptr}
    (now : Holds accs t) (ht : tok ∈ accs) (ha : a ∈ accs) (hb : b ∈ accs) (hc : c ∈ accs) (hd : d ∈ accs)
    (r0 : t.readU64 (p + 0) = a) (r1 : t.readU64 (p + 8) = b)
    (r2 : t.readU64 (p + 16) = c) (r3 : t.readU64 (p + 24) = d)
    (lo : AllocBound.frameTop callDepthCpi + 344 ≤ t.stackSp.toNat)
    (visible : SeedsKept t.stackSp t.mem (p + 112) (if p + 112 == 0 then 0 else 1)) :
    Same (Seen cpiPriv) (issue tok a b c d amount 6 (p + 112)) t := by
  have h := exec_same (C := Seen cpiPriv) (amount := amount) (decimals := 6) (fun _ _ h => h)
    now ht ha hb hc hd r0 r1 r2 r3 lo visible
  unfold Same
  rw [issue_eq { t with cpiHandler := guardHandler (Seen cpiPriv) t.cpiHandler } p tok a b c d amount
      (p + 112) r0 r1 r2 r3, issue_eq t p tok a b c d amount (p + 112) r0 r1 r2 r3]
  exact h

set_option maxHeartbeats 1200000 in
theorem send_same [GuardCode] {accs : List AccountView} {s : SvmState} {tok a b c d amount cfg : Ptr}
    (holds : Holds accs s) (sp : s.stackSp = stackCell)
    (ht : tok ∈ accs) (ha : a ∈ accs) (hb : b ∈ accs) (hc : c ∈ accs) (hd : d ∈ accs) :
    Same (Seen cpiPriv) (send tok a b c d amount cfg) s := by
  unfold send
  refine quiet_bind (stackAlloc_quiet _) fun p u run _ => ?_
  obtain ⟨hp, rfl⟩ := (stackAlloc_ok_iff ..).mp run
  have atP : p = stackCell - 128 := by rw [hp, sp]; rfl
  have fit : p.toNat + 128 ≤ 2 ^ 64 := by rw [atP]; decide
  have top : p.toNat + 128 ≤ stackCell.toNat := by rw [atP]; decide
  have lo : AllocBound.frameTop callDepthCpi + 344 ≤ p.toNat := by rw [atP]; decide
  refine quiet_bind (stage_quiet _ _ _ _ _ _) fun group t written _ => ?_
  rw [stage_eq] at written
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj written
  let u := { s with stackSp := p }
  let t := staged u p a b c d cfg
  obtain ⟨r0, r1, r2, r3⟩ := stage_reads u p a b c d cfg fit
  obtain ⟨stack, slots, -⟩ := stage_meta u p a b c d cfg
  have stack' : t.stackSp = p := stack
  have now : Holds accs t := by
    refine holds.of_same (fun x hx => stage_out u p a b c d cfg fit x ?_) slots ?_
    · have : stackCell.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    · rw [stack']
      omega
  have visible : SeedsKept t.stackSp t.mem (p + 112) (if p + 112 == 0 then 0 else 1) := by
    rw [stack', ite_eq_right (by rw [atP]; decide)]
    exact kept u p a b c d cfg (Nat.le_trans (Nat.le_add_right _ _) lo) top
  exact issue_same now ht ha hb hc hd r0 r1 r2 r3 (by rw [stack']; exact lo) visible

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
  obtain rfl := CheckedDeposit.unchanged ok
  refine quiet_bind (CheckedDeposit.parse_quiet _) fun ⟨src, mint, dst, owner, token, ix, pid⟩ t run _ => ?_
  obtain ⟨rfl, enough, rfl, rfl, rfl, rfl, rfl, rfl, rfl, n0, n1, n2, n3, n4⟩ :=
    valid.parseStrict5_ok run
  refine quiet_bind (require_quiet _ _) fun _ t ok _ => ?_
  obtain rfl := CheckedDeposit.unchanged ok
  refine quiet_bind (loadU64_quiet _) fun a t read _ => ?_
  cases read
  refine quiet_bind (loadU64_quiet _) fun cfg t read _ => ?_
  cases read
  refine quiet_bind (require_quiet _ _) fun _ t ok _ => ?_
  obtain rfl := CheckedDeposit.unchanged ok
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
  refine quiet_bind (target_quiet _ _) fun _ z ok _ => ?_
  obtain rfl := target_same ok
  refine quiet_bind (token_quiet _) fun r z ok _ => ?_
  cases r
  obtain rfl := (CPI.checkTokenProg_sound _ _ _ ok).1
  exact send_same (standing.holds (Nat.le_refl _)) sp (mem_slots p 4) (mem_slots p 0)
    (mem_slots p 1) (mem_slots p 2) (mem_slots p 3)

end Examples.VaultTransfer
