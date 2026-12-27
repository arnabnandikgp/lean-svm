/-
  LeanSVM.Compiler.AllocHostSafe (`lean-svm#173`): the host-safety check of a program with `alloc`: the log, clock
  and rent calls, program addresses, return data, comparisons and invocations. The spill check follows clock and rent writes,
  `PdaWitness.checkPdaArgs` follows program-address arguments and `checkReturnSites` bounds the payload.
  `ReplySites.checked` handles return-data reads, comparisons and copies.
  `PdaWitness.checkLogArgs` checks binary log descriptors and their field bytes.
-/
import LeanSVM.Compiler.ReplySites
import LeanSVM.Compiler.PdaWitness

set_option autoImplicit false

namespace LeanSVM.Compiler.HostSafeCert

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement ProgramCallRefinement
open CertifiedAdmissibility ExecutionContract RuntimeFrameSafety SpillReachability
open RuntimeHostSafety RuntimeHostHandlers LowerSyscallFraming HostSafePrimitives RuntimeCpiPrivacy

def pdaSyscalls : List String := ["sol_create_program_address", "sol_try_find_program_address"]

/-- Allow the covered calls with `alloc`. Invocations, return-data reads
and comparisons still require an empty read-only data section. -/
def checkAllocSyscalls (p : Program) : Bool :=
  p.allocates && hasOnlySyscallsIn (staticHostSyscalls ++ pdaSyscalls ++ ["sol_set_return_data", "sol_get_return_data", "sol_memcmp_", "sol_memcpy_", "sol_log_data", "sol_invoke_signed_c"]) p &&
    (p.rodata.size == 0 || (!programUsesSyscall p "sol_invoke_signed_c" &&
      !programUsesSyscall p "sol_get_return_data" && !programUsesSyscall p "sol_memcmp_" &&
      !programUsesSyscall p "sol_memcpy_" && !programUsesSyscall p "sol_log_data"))

/-- What the host-safety check asks about calls to other programs: at every reached one, the call reads the same from
any memory that differs on private bytes only. A program without such calls has this trivially
(`invokeSafe_of_noInvoke`). -/
def InvokeSafe (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop :=
  ∀ f fc d saved dst args ss D ir env,
    ReachD p ec hs x f fc d saved D (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir env →
    ∀ machMem, MemAgreeOutside x.privateRegion ir.mem machMem →
      RuntimeHostSafety.HostRespectsPrivate x.privateRegion env.cpiHandler env.cpiReturnDataHandler →
      (∀ a, ¬ x.privateRegion a) ∨ (RuntimeHostSafety.Rejected (evalCallArgs ir args) ir.mem env ∧
        RuntimeHostSafety.Rejected (evalCallArgs ir args) machMem env) ∨ HostMemoryContract x.privateRegion env (evalCallArgs ir args) ir.mem machMem

theorem invokeSafe_of_noInvoke {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    (none : programUsesSyscall p "sol_invoke_signed_c" = false) : InvokeSafe p ec hs x := by
  intro f fc d saved dst args ss D ir env reach
  have used := programUsesSyscall_of_reach (reach_to_irReach reach.toReach)
  rw [none] at used
  cases used

theorem invokeSafe_of_private_empty {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    (empty : ∀ a, ¬ x.privateRegion a) : InvokeSafe p ec hs x :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl empty

/-- A program with `alloc`. Where the clock and the rent are written, the spill check has checked (`sysvarPtrOk`);
the arguments of the program-address calls are followed by `checkPdaArgs`, which takes its input pointers from the
spill certificate. Every reached return-data read must be between the frames and the hidden cell. -/
def checkHostSafeAlloc (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert) (initStackSp : Int)
    (scert : SpillProgCert) (p : Program) : Bool :=
  checkAllocSyscalls p && ((hasOnlySyscallsIn staticHostSyscalls p ||
    PdaWitness.checkPdaArgs (spillSites fcert ec hs initStackSp scert p PdaWitness.isPdaSym) p) &&
    checkReturnSites fcert ec hs initStackSp scert p && (ReplySites.checked fcert ec hs initStackSp scert p &&
      PdaWitness.checkLogArgs (spillSites fcert ec hs initStackSp scert p PdaWitness.isLog) p scert
        (AllocBound.frameTop fcert.maxDepth)))

theorem syscallRodataOk_of_checkAllocSyscalls {fcert : FrameLayoutCert} {scert : SpillProgCert} {p : Program}
    {ec : FuncCert} {hs : List FuncCert} {initStackSp : Int} {x : Input}
    (hAlloc : checkAllocSyscalls p = true)
    (hProg : checkSpillProgFrame fcert ec hs initStackSp scert p = true) :
    SyscallRodataOk scert p x := by
  simp only [checkAllocSyscalls, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hAlloc
  obtain ⟨⟨allocates, only⟩, empty | calls⟩ := hAlloc
  · exact Or.inr (Or.inl empty)
  refine Or.inr (Or.inr ⟨checkSpillProgFrame_allocLo hProg allocates, fun _ _ sym _ _ _ _ hr => ?_⟩)
  have mem := syscall_sym_mem_of_hasOnlySyscallsIn only hr
  obtain ⟨⟨calls, noCopy⟩, noLog⟩ := calls
  have copy : sym ≠ "sol_memcpy_" := fun eq => by
    subst sym
    rw [programUsesSyscall_of_reach hr] at noCopy
    cases noCopy
  have logData : sym ≠ "sol_log_data" := fun eq => by
    subst sym
    rw [programUsesSyscall_of_reach hr] at noLog
    cases noLog
  have get : sym ≠ "sol_get_return_data" := by
    intro eq
    subst eq
    have := calls.1.2
    rw [programUsesSyscall_of_reach hr] at this
    cases this
  have cmp : sym ≠ "sol_memcmp_" := by
    intro eq
    subst eq
    have := calls.2
    rw [programUsesSyscall_of_reach hr] at this
    cases this
  have other : sym ≠ "sol_invoke_signed_c" := by
    intro eq
    subst eq
    have := calls.1.1
    rw [programUsesSyscall_of_reach hr] at this
    cases this
  simp only [staticHostSyscalls, pdaSyscalls, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, other, get, cmp, copy, logData] at mem ⊢
  exact mem

/-- Every address read by the host is above the spill frames and below
the hidden counter. The induction follows the runtime byte reader. -/
theorem return_visible {floor : Nat} {addr : UInt64} {len : Nat} {R : UInt64 → Prop}
    (outside : ∀ a, R a → a.toNat < floor ∨ stackCell.toNat ≤ a.toNat)
    (low : floor ≤ addr.toNat) (high : addr.toNat + len ≤ stackCell.toNat) :
    BytesVisible R addr len := by
  induction len generalizing addr with
  | zero => trivial
  | succ n ih =>
    have cell : stackCell.toNat = 8590196728 := by decide
    have step : (addr + 1).toNat = addr.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    exact ⟨fun h => by have := outside addr h; omega, ih (by omega) (by omega)⟩

/-- `HostSafePriv` of a program with `alloc`: the pointers are those the spill check passed. -/
theorem hostSafe_of_checkHostSafeAlloc {fcert : FrameLayoutCert} {scert : SpillProgCert} {p : Program}
    {ec : FuncCert} {hs : List FuncCert} {x : Input}
    (hAlloc : checkHostSafeAlloc fcert ec hs x.initStackSp.toNat scert p = true)
    (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillTransfer.SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo
      scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    (invoke : InvokeSafe p ec hs x) :
    HostSafePriv p ec hs x.privateRegion x := by
  simp only [checkHostSafeAlloc, checkAllocSyscalls, Bool.and_eq_true] at hAlloc
  intro f fc d saved dst sym args ss D ir env hr hActive hD machMem agree handler
  have allowed := syscall_sym_mem_of_hasOnlySyscallsIn hAlloc.1.1.2 (reach_to_irReach hr.toReach)
  have some := checkSpillProgFrame_allocLo hProg hAlloc.1.1.1
  have pda : PdaWitness.isPdaSym sym = true → SyscallArgsSafe D (ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved)
      x.privateRegion sym (evalCallArgs ir args) env ir.mem machMem := by
    intro isPda
    refine PdaWitness.pdaArgs_safe_of_spill walk? hWalk ?_ hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero some
      hr isPda hActive hD (fun _ h => Or.inl h) agree
    refine (Bool.or_eq_true _ _ |>.mp hAlloc.2.1.1).resolve_left fun static => ?_
    have mem := syscall_sym_mem_of_hasOnlySyscallsIn static (reach_to_irReach hr.toReach)
    simp only [PdaWitness.isPdaSym, Bool.or_eq_true, beq_iff_eq] at isPda
    rcases isPda with rfl | rfl
    · simp [staticHostSyscalls] at mem
    · simp [staticHostSyscalls] at mem
  have apart : ∀ n, sysvarSlotBytes? sym = .some n →
      (evalCallArgs ir args).1.toNat + n ≤ 2 ^ 64 ∧
      BufferSeparated (evalCallArgs ir args).1 n (ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved) := by
    intro n len
    obtain ⟨_, below, away⟩ := reach_syscall_writes_apart walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit
      hZero some hr len
    have cell : stackCell.toNat = 8590196728 := by decide
    refine ⟨by omega, fun a inside => ?_⟩
    have at_ : (evalCallArgs ir args).1 + UInt64.ofNat (a.toNat - (evalCallArgs ir args).1.toNat) = a := by
      have := a.toNat_lt
      have lo := inside.1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt
        (show a.toNat - (evalCallArgs ir args).1.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have := away (a.toNat - (evalCallArgs ir args).1.toNat) (by have := inside.1; have := inside.2; omega)
    rwa [at_] at this
  have reply : ReplySites.want sym = true →
      SyscallArgsSafe D (ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved)
        x.privateRegion sym (evalCallArgs ir args) env ir.mem machMem := by
    intro wanted
    obtain ⟨e, found, models, boxes⟩ := reach_site_env_boxes walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero hr wanted
    obtain ⟨_, below, _⟩ := reach_alloc_inside walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero some
    refine ReplySites.site_safe models (fun a h => .inl (below a (hPrivEq ▸ hD a h))) hActive (fun a h => ?_)
      (fun r n z eq i hi => (boxes r n z eq i hi).1)
      (List.all_eq_true.mp hAlloc.2.2.1 _ found)
    have bounds := frameSpillPrivate_subset_backendPrivate (checkFrameLayout_max hLay).2 hCert hSpLo hSpHi
      (p := p) (hPrivEq ▸ hD a h)
    exact ⟨bounds.1, Nat.lt_of_lt_of_le bounds.2 (by decide)⟩
  simp only [staticHostSyscalls, pdaSyscalls, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · exact fun _ _ _ => apart 40 rfl
  · exact fun _ _ _ => apart 24 rfl
  · exact pda rfl
  · exact pda rfl
  · intro _ _
    obtain ⟨low, high⟩ := reach_return_window walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero
      hr hAlloc.2.1.2
    obtain ⟨_, below, _⟩ := reach_alloc_inside walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero some
    exact return_visible (fun a h => .inl (below a (hPrivEq ▸ hD a h))) low high
  · exact reply rfl
  · exact reply rfl
  · exact reply rfl
  · exact PdaWitness.log_safe_of_spill walk? hWalk hAlloc.2.2.2 hLay hCert hSpLo hSpHi hProg hPrivEq hInit
      hZero some hr rfl hActive hD (fun _ h => Or.inl h) agree
  · exact invoke f fc d saved dst args ss D ir env hr machMem (fun a no => agree a fun h => no (hD a h)) handler

end LeanSVM.Compiler.HostSafeCert

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostSafeCert.return_visible"
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostSafeCert.checkHostSafeAlloc"
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostSafeCert.syscallRodataOk_of_checkAllocSyscalls"
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostSafeCert.hostSafe_of_checkHostSafeAlloc"
