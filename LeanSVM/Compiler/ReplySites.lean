import LeanSVM.Compiler.HostSafeCert

/-! Return-data reads, comparisons and copies are checked at each reachable call.
Write buffers must be allocated between the frames and the stack cell. Reads
may also use account memory or a pointer with a proven frame exclusion. -/
set_option autoImplicit false
namespace LeanSVM.Compiler.ReplySites
open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement ProgramCallRefinement
open CertifiedAdmissibility ExecutionContract RuntimeFrameSafety SpillReachability
open RuntimeHostSafety LowerSyscallFraming SpillSafeProofs SpillTransfer

def buffer (floor : Nat) (v : SpillVal) (n : Nat) : Bool :=
  match v with
  | .regionPtr bl bh l h => decide (bl ≤ l ∧ h + n ≤ bh ∧
      (floor : Int) ≤ 0x200001000 + l ∧ 0x200001000 + h + n ≤ (stackCell.toNat : Int))
  | _ => false

def readable (floor : Nat) (v : SpillVal) (n : Nat) : Bool :=
  buffer floor v n || (0 < farRoom v && n ≤ farRoom v) ||
    match v with
    | .noFrame f room => decide (0x200001000 + f ≥ (floor : Int) ∧ n ≤ room)
    | _ => false

/-- A clean caller-owned range has a separate, reachability-derived
visibility proof. Never infer that fact from its size alone. -/
def copySource (floor : Nat) (v : SpillVal) (n : Nat) : Bool :=
  readable floor v n || match v with
    | .callerBox true bytes _ => decide (n ≤ bytes)
    | _ => false

def want (s : String) := s == "sol_get_return_data" || s == "sol_memcmp_" || s == "sol_memcpy_"

def check (floor : Nat) (site : HostCall × SpillEnv) : Bool :=
  let arg (i : Nat) := (site.1.2.2[i]?.map site.2.get).getD .unknown
  match site.1.2.1 with
  | "sol_get_return_data" =>
    match arg 1 with
    | .const n => buffer floor (arg 0) n.toNat && buffer floor (arg 2) 32
    | _ => false
  | "sol_memcmp_" =>
    match arg 2 with
    | .const n => readable floor (arg 0) n.toNat && readable floor (arg 1) n.toNat && buffer floor (arg 3) 4
    | _ => false
  | "sol_memcpy_" =>
    match arg 2 with
    | .const n => copySource floor (arg 1) n.toNat && buffer floor (arg 0) n.toNat
    | _ => false
  | _ => false

def checked (layout : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert) (sp : Int)
    (scert : SpillProgCert) (p : Program) : Bool :=
  (spillSites layout ec hs sp scert p want).all (check (AllocBound.frameTop layout.maxDepth))

variable {floor : Nat} {D : Ptr → Prop} {walk? : Option SpillWalkSpec} {k : Nat} {sp frameLo : Int}
  {v : SpillVal} {p : Ptr} {n : Nat}

theorem buffer_sound (m : ValModelsOpt walk? k sp frameLo v p)
    (ok : buffer floor v n = true) :
    floor ≤ p.toNat ∧ p.toNat + n ≤ stackCell.toNat := by
  unfold buffer at ok
  split at ok
  · rename_i bl bh l h
    have addr : (SpillVal.regionPtr bl bh l h).Models sp frameLo p := by cases walk? <;> exact m
    simp only [SpillVal.Models, spillAddr] at addr
    simp only [decide_eq_true_eq] at ok
    omega
  · contradiction

private theorem read_visible (safe : ∀ i : Nat, i < n → ¬ D (p + UInt64.ofNat i)) : BytesVisible D p n := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    refine ⟨by simpa using safe 0 (Nat.zero_lt_succ n), ih (fun i hi => ?_)⟩
    rw [UInt64.add_assoc, ← show UInt64.ofNat 1 = 1 from rfl, ← UInt64.ofNat_add]
    exact safe _ (by omega)

private theorem readable_sound (m : ValModelsOpt walk? k sp frameLo v p)
    (below : ∀ a, D a → a.toNat < floor ∨ stackCell.toNat ≤ a.toNat) (backend : ∀ a, D a → STACK_MEM_LO.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat)
    (ok : readable floor v n = true) : BytesVisible D p n := by
  have cell : stackCell.toNat = 0x20003FFF8 := by decide
  have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  simp only [readable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  apply read_visible
  intro i h hit
  have lt := below _ hit
  obtain ⟨base, bound⟩ := backend _ hit
  rcases ok with (buf | ⟨pos, room⟩) | outside
  · obtain ⟨low, top⟩ := buffer_sound m buf
    rw [u64_add_ofNat_toNat_noWrap (by omega)] at lt
    omega
  · obtain ⟨low, top⟩ := farRoom_sound m pos
    rw [u64_add_ofNat_toNat_noWrap (by omega)] at bound
    omega
  · split at outside
    · rename_i f room
      have nd : (SpillVal.noFrame f room).Models sp frameLo p := by cases walk? <;> exact m
      simp only [decide_eq_true_eq] at outside
      have h0 := nd i (by omega)
      have pt : (p + UInt64.ofNat i).toNat = (p.toNat + i) % 2 ^ 64 := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod]
      rw [← pt] at h0
      have low : STACK_MEM_LO.toNat = 0x200000000 := rfl
      have high : ACC_MEM_LO.toNat = 0x400000000 := rfl
      omega
    · contradiction

private theorem write_apart {R : Ptr → Prop} {t : Nat}
    (m : ValModelsOpt walk? k sp frameLo v p)
    (below : ∀ a, R a → a.toNat < floor ∨ stackCell.toNat ≤ a.toNat) (ok : buffer floor v n = true) (le : t ≤ n) :
    p.toNat + t ≤ 2 ^ 64 ∧ BufferSeparated p t R := by
  have cell : stackCell.toNat = 0x20003FFF8 := by decide
  obtain ⟨lo, hi⟩ := buffer_sound m ok
  refine ⟨by omega, fun a h hr => ?_⟩
  have := below a hr
  unfold Buffer at h
  omega

private theorem arg_model {env : SpillEnv} {ir : IRState}
    (models : SpillEnvModels (ir.stackPtr.toNat : Int) frameLo env ir walk? false)
    (args : Array VReg) (i : Nat) :
    ∃ k, ValModelsOpt walk? k ir.stackPtr.toNat frameLo ((args[i]?.map env.get).getD .unknown)
      (if h : i < args.size then ir.vregs args[i] else 0) := by
    by_cases h : i < args.size
    · simp only [h, ↓reduceDIte, Array.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
      exact with_envModels_reg_val models _ fun k reg => ⟨k, reg⟩
    · simp only [h, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt h),
        Option.map_none, Option.getD_none]
      exact ⟨0, by cases walk? <;> trivial⟩

theorem compare_visible {env : SpillEnv} {ir : IRState} {dst : Option VReg} {args : Array VReg}
    (models : SpillEnvModels (ir.stackPtr.toNat : Int) frameLo env ir walk? false)
    (outside : ∀ a, D a → a.toNat < floor ∨ stackCell.toNat ≤ a.toNat)
    (backend : ∀ a, D a → STACK_MEM_LO.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat)
    (pass : check floor ((dst, "sol_memcmp_", args), env) = true) :
    BytesVisible D (evalCallArgs ir args).1 (evalCallArgs ir args).2.2.1.toNat ∧
    BytesVisible D (evalCallArgs ir args).2.1 (evalCallArgs ir args).2.2.1.toNat := by
  obtain ⟨_, m0⟩ := arg_model models args 0
  obtain ⟨_, m1⟩ := arg_model models args 1
  obtain ⟨_, m2⟩ := arg_model models args 2
  simp only [check] at pass
  split at pass
  · rename_i n eq
    rw [eq] at m2
    have en : (evalCallArgs ir args).2.2.1 = n := by cases walk? <;> exact m2
    rw [en]
    obtain ⟨both, -⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨readable_sound m0 outside backend a, readable_sound m1 outside backend b⟩
  · contradiction

def BoxReads (D : Ptr → Prop) (env : SpillEnv) (ir : IRState) : Prop :=
  ∀ r n z, env.get r = .callerBox true n z → ∀ i < n, ¬ D (ir.vregs r + UInt64.ofNat i)

private theorem source_visible {env : SpillEnv} {ir : IRState} {args : Array VReg}
    (models : SpillEnvModels (ir.stackPtr.toNat : Int) frameLo env ir walk? false)
    (boxes : BoxReads D env ir)
    (outside : ∀ a, D a → a.toNat < floor ∨ stackCell.toNat ≤ a.toNat)
    (backend : ∀ a, D a → STACK_MEM_LO.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat)
    (pass : copySource floor ((args[1]?.map env.get).getD .unknown) n = true) :
    BytesVisible D (evalCallArgs ir args).2.1 n := by
  obtain ⟨_, m⟩ := arg_model models args 1
  rcases Bool.or_eq_true_iff.mp pass with normal | box
  · exact readable_sound m outside backend normal
  · by_cases h : 1 < args.size
    · simp only [Array.getElem?_eq_getElem h, Option.map_some, Option.getD_some] at box
      split at box
      · rename_i cap zone eq
        have bound : n ≤ cap := of_decide_eq_true box
        change BytesVisible D (if h : 1 < args.size then ir.vregs args[1] else 0) n
        rw [dite_eq_left h]
        exact read_visible fun i hi => boxes _ _ _ eq i (Nat.lt_of_lt_of_le hi bound)
      · contradiction
    · simp only [Array.getElem?_eq_none (Nat.le_of_not_lt h), Option.map_none, Option.getD_none] at box
      contradiction

theorem copy_visible {env : SpillEnv} {ir : IRState} {dst : Option VReg} {args : Array VReg}
    (models : SpillEnvModels (ir.stackPtr.toNat : Int) frameLo env ir walk? false)
    (outside : ∀ a, D a → a.toNat < floor ∨ stackCell.toNat ≤ a.toNat)
    (backend : ∀ a, D a → STACK_MEM_LO.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat)
    (boxes : BoxReads D env ir)
    (pass : check floor ((dst, "sol_memcpy_", args), env) = true) :
    BytesVisible D (evalCallArgs ir args).2.1 (evalCallArgs ir args).2.2.1.toNat := by
  obtain ⟨_, m2⟩ := arg_model models args 2
  simp only [check] at pass
  split at pass
  · rename_i n eq
    rw [eq] at m2
    have en : (evalCallArgs ir args).2.2.1 = n := by cases walk? <;> exact m2
    rw [en]
    exact source_visible (args := args) models boxes outside backend (Bool.and_eq_true_iff.mp pass).1
  · contradiction

theorem site_safe {env : SpillEnv} {ir : IRState} {dst : Option VReg} {args : Array VReg}
    {sym : String} {priv prot : Ptr → Prop} {md : Host} {machMem : Memory}
    (models : SpillEnvModels (ir.stackPtr.toNat : Int) frameLo env ir walk? false)
    (below : ∀ a, D a → a.toNat < floor ∨ stackCell.toNat ≤ a.toNat) (active : ∀ a, prot a → D a)
    (backend : ∀ a, D a → STACK_MEM_LO.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat)
    (boxes : BoxReads D env ir)
    (pass : check floor ((dst, sym, args), env) = true) :
    SyscallArgsSafe D prot priv sym (evalCallArgs ir args) md ir.mem machMem := by
  let arg (i : Nat) := (args[i]?.map env.get).getD .unknown
  let word (i : Nat) : UInt64 := if h : i < args.size then ir.vregs args[i] else 0
  have regs (i : Nat) : ∃ k, ValModelsOpt walk? k ir.stackPtr.toNat frameLo (arg i) (word i) := by
    exact arg_model models args i
  have belowProt := fun a (h : prot a) => below a (active a h)
  obtain ⟨_, m0⟩ := regs 0
  obtain ⟨_, m1⟩ := regs 1
  obtain ⟨_, m2⟩ := regs 2
  obtain ⟨_, m3⟩ := regs 3
  simp only [check] at pass
  change SyscallArgsSafe D prot priv sym (word 0, word 1, word 2, word 3, word 4) md ir.mem machMem
  split at pass
  · split at pass
    · rename_i n eq
      change arg 1 = .const n at eq
      rw [eq] at m1
      have en : word 1 = n := by cases walk? <;> exact m1
      rw [en]
      intro _
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp pass
      exact ⟨(write_apart m0 belowProt a (Nat.min_le_left _ _)).1,
        (write_apart m0 belowProt a (Nat.min_le_left _ _)).2, write_apart m2 belowProt b (Nat.le_refl _)⟩
    · contradiction
  · split at pass
    · rename_i n eq
      change arg 2 = .const n at eq
      rw [eq] at m2
      have en : word 2 = n := by cases walk? <;> exact m2
      rw [en]
      intro _
      obtain ⟨both, c⟩ := Bool.and_eq_true_iff.mp pass
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨readable_sound m0 below backend a, readable_sound m1 below backend b,
        (write_apart m3 belowProt c (Nat.le_refl _)).2⟩
    · contradiction
  · split at pass
    · rename_i n eq
      change arg 2 = .const n at eq
      rw [eq] at m2
      have en : word 2 = n := by cases walk? <;> exact m2
      rw [en]
      intro _ _
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp pass
      exact ⟨source_visible (args := args) models boxes below backend a,
        write_apart m0 belowProt b (Nat.le_refl _)⟩
    · contradiction
  · contradiction

end LeanSVM.Compiler.ReplySites
