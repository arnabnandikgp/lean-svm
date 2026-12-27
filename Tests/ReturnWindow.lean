import LeanSVM.Compiler.SpillReachability

/-! The frame boundary is inclusive, the counter address exclusive. -/
open LeanSVM LeanSVM.Compiler SpillReachability
namespace Tests.ReturnWindow

private def check (ptr len : SpillVal) (args : Array VReg := #[0, 1]) : Bool :=
  returnWindow (AllocBound.frameTop 1)
    ((none, "sol_set_return_data", args), { entries := [(0, ptr), (1, len)] })

private def last : Int := 8590196728 - 0x200001000

example : check (.regionPtr 4096 4104 4096 4096) (.const 8) = true := by decide +kernel
example : check (.regionPtr 4095 4104 4095 4096) (.const 8) = false := by decide +kernel
example : check (.regionPtr 4096 4104 4096 4096) (.const 9) = false := by decide +kernel
example : check (.regionPtr 4096 4104 4096 4096) .unknown = false := by decide +kernel
example : check (.regionPtr 4096 4104 4096 4096) (.const 8) #[0] = false := by decide +kernel
example : check (.regionPtr 4096 last 4096 (last - 72)) (.const 72) = true := by decide +kernel
example : check (.regionPtr 4096 (last + 1) 4096 (last - 71)) (.const 72) = false := by decide +kernel
example : check (.inputPtr 0 0) (.const 8) = false := by decide +kernel
example : check .unknown (.const 8) = false := by decide +kernel

end Tests.ReturnWindow
