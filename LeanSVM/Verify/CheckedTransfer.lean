import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.Hygiene

/-! A successful TransferChecked with distinct accounts moves exactly the
requested number of atoms. The postcondition uses unbounded quantities. -/
set_option autoImplicit false

namespace LeanSVM.Verify.CheckedTransfer
open LeanSVM SplTransferAuto

theorem distinct {s t : SvmState} {src dst : AccountView} {amt : UInt64}
    (effect : SplTransferEffect src dst amt s t)
    (keys : accKey s src ≠ accKey s dst) :
    (splBalance t src).toNat + amt.toNat = (splBalance s src).toNat ∧
    (splBalance t dst).toNat = (splBalance s dst).toNat + amt.toNat ∧
    (splBalance t src).toNat + (splBalance t dst).toNat =
      (splBalance s src).toNat + (splBalance s dst).toNat := by
  rcases effect.2 with ⟨same, _⟩ | ⟨_, enough, fits, debit, credit⟩
  · exact False.elim (keys same)
  rw [debit, credit, UInt64.toNat_add, Nat.mod_eq_of_lt fits, UInt64.toNat_sub_of_le _ _
    (UInt64.le_iff_toNat_le.mpr enough)]
  omega

theorem deposit {s t : SvmState} {token src mint dst owner : AccountView} {amt : UInt64} {decimals : UInt8}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 376) (geo : TransferGeometry s token src mint dst owner)
    (keys : accKey s src ≠ accKey s dst) (slots : spansDisjoint src 253 dst 253)
    (run : CPI.tokenTransferChecked token src mint dst owner amt decimals s = .ok () t) :
    SplTransferPrivileges s src mint dst owner ∧
    (splBalance t src).toNat + amt.toNat = (splBalance s src).toNat ∧
    (splBalance t dst).toNat = (splBalance s dst).toNat + amt.toNat ∧
    (splBalance t src).toNat + (splBalance t dst).toNat =
      (splBalance s src).toNat + (splBalance s dst).toNat := by
  obtain ⟨effect, _, privileges, _⟩ := spl_transfer_checked_full_spec policy room geo (fun _ => slots) run
  exact ⟨privileges, distinct effect keys⟩

end LeanSVM.Verify.CheckedTransfer

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CheckedTransfer."
