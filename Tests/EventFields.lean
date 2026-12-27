import LeanSVM.Compiler.PdaWitness

namespace Tests.EventFields
open LeanSVM.Compiler PdaWitness

private def accepts (size count : UInt64) (between : List Stmt := []) : Bool :=
  checkLogs (fun _ _ => 0) (fun _ _ => none) ⟨[], [], 0⟩
    ([.alloc 1 48, .binImm .add64 2 1 16, .store .b8 1 0 2, .constImm 3 size,
      .store .b8 1 8 3, .constImm 4 count] ++ between ++ [.syscall none "sol_log_data" #[1, 4]])

-- Exact end, one byte beyond, incomplete second descriptor, and table beyond the allocation.
example : accepts 32 1 = true := by decide
example : accepts 33 1 = false := by decide
example : accepts 32 2 = false := by decide
example : accepts 32 4 = false := by decide
-- A later partial store or host call invalidates the descriptor.
example : accepts 32 1 [.store .b1 1 1 3] = false := by decide
example : accepts 32 1 [.syscall none "sol_memcpy_" #[2, 0, 3]] = false := by decide
-- An unknown length and an unclassified source cannot justify a payload read.
example : accepts 32 1 [.store .b8 1 8 0] = false := by decide
example : accepts 32 1 [.store .b8 1 0 0] = false := by decide

end Tests.EventFields
