import LeanSVM.Compiler.CertKernel

open LeanSVM.Compiler.CertKernel

-- The number of workers and the amount of work in one module are independent.
example : loweringModuleCount 0 8 = 0 := by decide +kernel
example : loweringModuleCount 15 8 = 0 := by decide +kernel
example : loweringModuleCount 64 1 = 16 := by decide +kernel
example : loweringModuleCount 155 2 = 39 := by decide +kernel
example : loweringModuleCount 155 0 = 39 := by decide +kernel
example : loweringModuleCount 16 30 = 16 := by decide +kernel

example (n jobs : Nat) (large : 64 ≤ n) :
    n ≤ 4 * loweringModuleCount n jobs ∧ loweringModuleCount n jobs ≤ n := by
  unfold loweringModuleCount
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  split <;> omega
