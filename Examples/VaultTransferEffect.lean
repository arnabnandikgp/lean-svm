import Examples.VaultTransferProof
import Examples.VaultTransferSigner
import LeanSVM.Verify.CheckedTransfer
import LeanSVM.Svm.ElfStep

/-! C09. On accepted machine runs, read the amount from the actual parsed
instruction and compare the two complete u64 balances as natural numbers.
The certificate, canonical distinct accounts, stack room, token semantics
and platform rules are separate premises. -/
set_option autoImplicit false
namespace Examples.VaultTransfer
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto LeanSVM.Svm
open LeanSVM.Compiler LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerObservation LeanSVM.SBPF.AssembleSound

def Parsed (s : SvmState) (src mint dst owner token : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) : Prop :=
  Input.parseStrict5 ACC_MEM_LO Err.invalidAccountData s = .ok (src, mint, dst, owner, token, ix, pid) s

def Destination (s : SvmState) (dst : Ptr) : Prop :=
  let k := AccountView.keyPtr dst
  let word : UInt64 := 0x1010101010101010
  s.readU64 (k + 0) = word ∧ s.readU64 (k + 8) = word ∧
  s.readU64 (k + 16) = word ∧ s.readU64 (k + 24) = word

private theorem destination {s : SvmState} {d a : Ptr} {r : Unit} (h : target d a s = .ok r s) :
    Destination s d := by
  simp only [target, Bind.bind, SolanaM.bind, rawLoadU8, loadU64, rawLoadU64] at h
  cases r
  have checks := ((require_ok_iff ..).mp h).1
  simp only [Bool.and_eq_true_iff, beq_iff_eq] at checks
  exact ⟨checks.1.1.1.2, checks.1.1.2, checks.1.2, checks.2⟩

def Movement (s t : SvmState) (src dst auth amount cfg : Ptr) : Prop :=
  Authorized s auth cfg ∧ splOwner s src = accKey s auth ∧
  accCallerWritable s src = true ∧ accCallerWritable s dst = true ∧
  (splBalance t src).toNat + amount.toNat = (splBalance s src).toNat ∧
  (splBalance t dst).toNat = (splBalance s dst).toNat + amount.toNat ∧
  (splBalance t src).toNat + (splBalance t dst).toNat = (splBalance s src).toNat + (splBalance s dst).toNat

def Paid (s t : SvmState) : Prop :=
  ∃ src mint dst auth token ix pid,
    Parsed s src mint dst auth token ix pid ∧ s.readU64 ACC_MEM_LO = 5 ∧
    ix.len = 16 ∧ s.readU64 ix.ptr ≠ 0 ∧ s.readU64 (ix.ptr + 8) < 1099511627776 ∧
    Destination s dst ∧ Movement s t src dst auth (s.readU64 ix.ptr) (s.readU64 (ix.ptr + 8))

/-- No delegated authority or outer signature on the token slots.
The transaction fee payer is separate. -/
structure Assumptions (s : SvmState) : Prop where
  policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler
  room : MathSpecs.StackRoom s 472
  layout : ∀ src mint dst auth token ix pid, Parsed s src mint dst auth token ix pid →
    AgaveAuto.TransferContext s token src mint dst auth ∧
    (∀ x ∈ [src, mint, dst, auth], accCallerSigner s x = false) ∧
    s.readU32 (AccountView.dataPtr src + 72) = 0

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

set_option maxHeartbeats 1400000 in
private theorem movement {s t : SvmState} {src mint dst auth token amount cfg : Ptr}
    (assumptions : Assumptions s) (ctx : AgaveAuto.TransferContext s token src mint dst auth)
    (outer : ∀ x ∈ [src, mint, dst, auth], accCallerSigner s x = false)
    (direct : s.readU32 (AccountView.dataPtr src + 72) = 0)
    (run : send token src mint dst auth amount cfg s = .ok () t) :
    Movement s t src dst auth amount cfg := by
  unfold send at run
  obtain ⟨p, u, alloc, more⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hp, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  have room := assumptions.room
  have loc : p.toNat = s.stackSp.toNat - 128 := by
    rw [hp]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show 128 ≤ s.stackSp.toNat by
      have := room.1
      omega))
  have lo : 344 ≤ p.toNat := by have := room.1; omega
  have hi : p.toNat + 128 ≤ STACK_MEM_HI.toNat := by have := room.2; omega
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have fit : p.toNat + 128 ≤ 2 ^ 64 := by have := ACC_MEM_LO.toNat_lt; omega
  obtain ⟨group, ready, written, call⟩ := (bind_ok_iff ..).mp more
  rw [stage_eq] at written
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj written
  let pre := {s with stackSp := p}
  let v := staged pre p src mint dst auth cfg
  obtain ⟨stack, _, handler, program, slot, priv⟩ := stage_meta pre p src mint dst auth cfg
  obtain ⟨a, b, c, d⟩ := stage_reads pre p src mint dst auth cfg fit
  rw [issue_eq v p token src mint dst auth amount (p + 112) a b c d] at call
  have a' : v.readU64 p = src := by simpa only [UInt64.add_zero] using a
  have agree : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → v.mem x = s.mem x :=
    fun x hx => stage_out pre p src mint dst auth cfg fit x (by omega)
  have facts := SplTokenSpecs.transferChecked_general_from_prelude (s0 := s) (sA := v) (a := p)
    (fun m inv token _ => assumptions.policy.1 m inv (Or.inl token)) rfl handler program slot priv stack
    lo (by omega) agree a' b c d ctx.tokenLo ctx.tokenEnd ctx.tokenId ctx.srcLo ctx.srcEnd ctx.dstLo ctx.dstEnd
    ctx.mintLo ctx.mintEnd ctx.authorityLo ctx.authorityEnd ctx.distinct ctx.disjoint call
  obtain ⟨⟨_, _, _, _, enough, fits, debit, credit, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sw, dw, sig, _⟩,
    owner⟩ := facts
  refine ⟨?_, owner.resolve_right (fun h => by rw [direct] at h; exact (by decide : (0 : UInt32) ≠ 1) h.1),
    sw, dw, ?_⟩
  · rcases sig with ⟨x, hx, _, yes⟩ | ⟨u, kept, yes⟩
    · rw [outer x hx] at yes
      contradiction
    · exact authorized lo hi ctx.authorityLo ctx.authorityEnd kept yes
  · rw [debit, credit, UInt64.toNat_add, Nat.mod_eq_of_lt fits, UInt64.toNat_sub_of_le _ _
      (UInt64.le_iff_toNat_le.mpr enough)]
    omega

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
  obtain ⟨_, _, config, r6⟩ := (bind_ok_iff ..).mp r5
  cases config
  obtain ⟨_, _, need, r7⟩ := (bind_ok_iff ..).mp r6
  obtain ⟨positive, rfl⟩ := (require_ok_iff ..).mp need
  obtain ⟨result, pre, targetRun, r8⟩ := (bind_ok_iff ..).mp r7
  obtain rfl := target_same targetRun
  obtain ⟨result, pre, check, sent⟩ := (bind_ok_iff ..).mp r8
  cases result
  obtain rfl := (CPI.checkTokenProg_sound _ _ _ check).1
  obtain ⟨ctx, outer, direct⟩ := assumptions.layout _ _ _ _ _ _ _ parse
  simp only [Bool.and_eq_true_iff, bne_iff_ne, decide_eq_true_eq] at positive
  refine ⟨src, mint, dst, owner, token, ix, pid, parse, beq_iff_eq.mp count, beq_iff_eq.mp length,
    positive.1, positive.2, destination targetRun, ?_⟩
  unfold Movement
  rw [balance agree ctx.srcLo ctx.srcEnd, balance agree ctx.dstLo ctx.dstEnd]
  exact movement assumptions ctx outer direct sent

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

end Examples.VaultTransfer

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Examples.VaultTransfer."
