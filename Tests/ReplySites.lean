import LeanSVM.Compiler.ReplySites
set_option autoImplicit false
open LeanSVM.Compiler LeanSVM.Compiler.SpillTransfer LeanSVM.Compiler.SpillReachability LeanSVM.Compiler.ReplySites

namespace ReplySiteTests

def reply (p n id : SpillVal) : HostCall × SpillEnv :=
  ((some 4, "sol_get_return_data", #[0, 1, 2]), { entries := [(0, p), (1, n), (2, id)] })

def compare (x y n result : SpillVal) : HostCall × SpillEnv :=
  ((none, "sol_memcmp_", #[0, 1, 2, 3]), { entries := [(0, x), (1, y), (2, n), (3, result)] })

def atOffset (k : Int) := SpillVal.regionPtr 8192 8584 (8192 + k) (8192 + k)
def floor : Nat := 0x200003000

example : check floor (reply (atOffset 184) (.const 166) (atOffset 352)) = true := by decide
example : check floor (reply (atOffset 184) .unknown (atOffset 352)) = false := by decide
example : check floor (reply (atOffset 184) (.const 166) (atOffset 361)) = false := by decide
example : check floor (reply (atOffset (-1)) (.const 166) (atOffset 352)) = false := by decide
example : check floor (reply (.regionPtr 0 300000 258000 258000) (.const 166) (atOffset 352)) = false := by decide
example : check floor (compare (atOffset 184) (.noFrame 8192 166) (.const 166) (atOffset 384)) = true := by decide
example : check floor (compare (atOffset 184) (.noFrame 8192 165) (.const 166) (atOffset 384)) = false := by decide
example : check floor (compare (atOffset 184) (.noFrame 8191 166) (.const 166) (atOffset 384)) = false := by decide
example : check floor (compare (atOffset 184) (.noFrame 8192 166) (.const 166) (atOffset 389)) = false := by decide
example : check floor (compare (atOffset 184) .unknown (.const 166) (atOffset 384)) = false := by decide
example : check floor ((none, "sol_memcmp_", #[0, 1, 2]), { entries := [] }) = false := by decide

def copy (dst src n : SpillVal) : HostCall × SpillEnv :=
  ((none, "sol_memcpy_", #[0, 1, 2]), { entries := [(0, dst), (1, src), (2, n)] })

example : check floor (copy (atOffset 360) (.noFrame 8192 32) (.const 32)) = true := by decide
example : check floor (copy (atOffset 361) (.noFrame 8192 32) (.const 32)) = false := by decide
example : check floor (copy (atOffset 360) (.noFrame 8192 31) (.const 32)) = false := by decide
example : check floor (copy (atOffset 360) (.noFrame 8192 32) .unknown) = false := by decide
example : check floor (copy (atOffset 360) .unknown (.const 32)) = false := by decide

end ReplySiteTests
