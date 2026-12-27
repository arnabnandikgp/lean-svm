import Examples.CheckedDepositEq
import LeanSVM.Verify.CheckedTransfer
import LeanSVM.Svm.ElfStep

/-! C08. On accepted machine runs, read the amount from the actual parsed
instruction and compare the two complete u64 balances as natural numbers.
The certificate, canonical distinct accounts, stack room, token semantics
and platform rules are separate premises. -/
set_option autoImplicit false
namespace Examples.CheckedDeposit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SplTransferAuto LeanSVM.Svm
open LeanSVM.Compiler LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerObservation LeanSVM.SBPF.AssembleSound

def Parsed (s : SvmState) (src mint dst owner token : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) : Prop :=
  Input.parseStrict5 ACC_MEM_LO Err.invalidAccountData s = .ok (src, mint, dst, owner, token, ix, pid) s

def Paid (s t : SvmState) : Prop :=
  ∃ src mint dst owner token ix pid,
    Parsed s src mint dst owner token ix pid ∧ s.readU64 ACC_MEM_LO = 5 ∧
    ix.len = 8 ∧ s.readU64 ix.ptr ≠ 0 ∧ SplTransferPrivileges s src mint dst owner ∧
    (splBalance t src).toNat + (s.readU64 ix.ptr).toNat = (splBalance s src).toNat ∧
    (splBalance t dst).toNat = (splBalance s dst).toNat + (s.readU64 ix.ptr).toNat ∧
    (splBalance t src).toNat + (splBalance t dst).toNat =
      (splBalance s src).toNat + (splBalance s dst).toNat

structure Assumptions (s : SvmState) : Prop where
  policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler
  room : MathSpecs.StackRoom s 376
  layout : ∀ src mint dst owner token ix pid, Parsed s src mint dst owner token ix pid →
    AgaveAuto.TransferContext s token src mint dst owner

private theorem balance {s' s t : SvmState} (agree : AccMemEq t s) {a : AccountView}
    (lo : ACC_MEM_LO.toNat ≤ a.toNat)
    (hi : a.toNat + 88 + (s'.readU64 (a + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64) :
    splBalance t a = splBalance s a := by
  unfold splBalance AccountView.dataPtr
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  apply agree.readU64
  all_goals rw [UInt64.toNat_add, UInt64.toNat_add, h88, h64, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

set_option maxHeartbeats 1000000 in
theorem transfer {s t u : SvmState} (assumptions : Assumptions s)
    (run : entry ACC_MEM_LO s = .ok () t) (agree : AccMemEq u t) : Paid s u := by
  unfold entry at run
  obtain ⟨_, _, load, r1⟩ := (bind_ok_iff _ _ _ _ _).mp run
  cases load
  obtain ⟨_, _, need, r2⟩ := (bind_ok_iff _ _ _ _ _).mp r1
  obtain ⟨count, rfl⟩ := (require_ok_iff ..).mp need
  obtain ⟨⟨src, mint, dst, owner, token, ix, pid⟩, mid, parse, r3⟩ := (bind_ok_iff _ _ _ _ _).mp r2
  have same := (Input.parseStrict5_sound _ _ _ _ _ _ _ _ _ _ _ parse).1
  subst mid
  obtain ⟨_, _, need, r4⟩ := (bind_ok_iff _ _ _ _ _).mp r3
  obtain ⟨length, rfl⟩ := (require_ok_iff ..).mp need
  obtain ⟨_, _, load, r5⟩ := (bind_ok_iff _ _ _ _ _).mp r4
  cases load
  obtain ⟨_, _, need, r6⟩ := (bind_ok_iff _ _ _ _ _).mp r5
  obtain ⟨positive, rfl⟩ := (require_ok_iff ..).mp need
  obtain ⟨result, pre, check, send⟩ := (bind_ok_iff _ _ _ _ _).mp r6
  cases result
  have same := (CPI.checkTokenProg_sound _ _ _ check).1
  subst pre
  obtain ⟨geo, keys, slots⟩ := TransferGeometry.of_context (assumptions.layout _ _ _ _ _ _ _ parse)
  refine ⟨src, mint, dst, owner, token, ix, pid, parse, beq_iff_eq.mp count, beq_iff_eq.mp length,
    by simpa using positive, ?_⟩
  rw [balance agree geo.srcLo geo.srcEnd, balance agree geo.dstLo geo.dstEnd]
  rw [direct_eq _ assumptions.room] at send
  exact CheckedTransfer.deposit assumptions.policy assumptions.room geo keys slots send

/-- Any *successful* machine execution pays the signed transfer amount.
A source failure rules out this machine outcome even for refused CPIs. -/
theorem machine_paid {so : ByteArray} (certificate : CertifiedElf so entry)
    {c metas signers data progId cpi linked returns z}
    (layout : Assumptions (instrStart c metas signers data progId cpi linked returns))
    (ran : ElfRan so c metas signers data progId cpi linked returns z) :
    Paid (instrStart c metas signers data progId cpi linked returns) (machineSvmState z) := by
  cases h : entry ACC_MEM_LO (instrStart c metas signers data progId cpi linked returns) with
  | err code post => exact (certificate.err _ _ _ _ _ _ _ _ _ _ _ ran.solana h ran.runs ran.succeeded).elim
  | ok result post =>
    cases result
    obtain ⟨out, halts, _, agree, _⟩ := certificate.ok _ _ _ _ _ _ _ _ _ ran.solana h
    rw [rawMachineHalts_deterministic _ _ _ _ _ ran.runs halts]
    exact transfer layout h agree

end Examples.CheckedDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Examples.CheckedDeposit."
