import LeanSVM.Compiler.PdaWitness

namespace Tests.HelperBlocks
open LeanSVM.Compiler SpillTransfer PdaWitness

-- Only the successful tag branch of a record helper supplies this fact.
example : callSiteWordVal true (.accWalkOff .nonDup 88) 4096 =
    .accWalkOff (.someAcc true) 88 := by rfl
example : callSiteWordVal true .unknown 4096 = .unknown := by rfl
example : callSiteWordVal true (.accWalkOff .any 88) 4096 = .unknown := by rfl

-- A movement payload after a branch. The header is written in this block,
-- but the allocation was made in a predecessor.
private def logBlock (mid : List Stmt := []) : Block :=
  { id := 1, params := #[], term := .ret 81
    stmts := ([.binImm .add64 76 6 16, .store .b8 6 0 76, .storeImm .b8 6 8 178,
      .constImm 80 1] ++ mid ++ [.syscall none "sol_log_data" #[6, 80], .constImm 81 0] : List Stmt).toArray }

private def checked (v : SpillVal) (mid : List Stmt := []) : Bool :=
  let b := logBlock mid
  let e : SpillEnv := { entries := [(6, v)] }
  checkLogs (fun _ _ => 0) (fun _ _ => none) (logStartAt 0x200003000 e b) b.stmts.toList

example : checked (.regionPtr 8192 8386 8192 8192) = true := by decide
example : checked (.regionPtr 8192 8385 8192 8192) = false := by decide
example : checked (.regionPtr 8192 8386 8192 8193) = false := by decide
example : checked (.regionPtr 8191 8392 8191 8191) = false := by decide
example : checked (.regionPtr 8192 258041 8192 8192) = false := by decide
example : checked .unknown = false := by decide
example : checked (.regionPtr 8192 8392 8192 8192) [.mov 6 2] = false := by decide
example : checked (.regionPtr 8192 8392 8192 8192) [.store .b1 6 0 3] = false := by decide

-- Only a clean caller range may supply the copy, with room for every byte.
example : ReplySites.copySource 0x200003000 (.callerBox true 32 .any) 32 = true := by decide
example : ReplySites.copySource 0x200003000 (.callerBox true 31 .any) 32 = false := by decide
example : ReplySites.copySource 0x200003000 (.callerBox false 32 .any) 32 = false := by decide
example : ReplySites.buffer 0x200003000 (.callerBox true 32 .any) 32 = false := by decide

end Tests.HelperBlocks
