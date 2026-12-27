import LeanSVM.CPI

/-! C08. A single classic SPL TransferChecked, with a transaction signer and
no PDA seeds. Five distinct account slots, amount in atoms, six decimals.
The token program enforces the mint, authority, precision and balance rules.
This fixture has no venue accounts or instructions. -/
set_option autoImplicit false

namespace Examples.CheckedDeposit
open LeanSVM

open LeanSVM.CPI in
@[inline] def issue (tokProg source mint dest authority : AccountView)
    (amount : UInt64) (decimals : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 12
  storeU64 data 1 amount
  storeU8  data 9 decimals
  writeMeta metas        source    1 0
  writeMeta (metas + 16) mint      0 0
  writeMeta (metas + 32) dest      1 0
  writeMeta (metas + 48) authority 0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) authority
  writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let rc ← sysInvokeSignedC buf infos 4 0 0
  SolanaM.require (rc == 0) rc

/-- Keep the shared helper's 32-byte staging area and exact descriptor.
Use the four live pointers directly when writing the account infos. -/
@[inline] def direct (tokProg source mint dest authority : AccountView)
    (amount : UInt64) (decimals : UInt8) : SolanaM Unit := do
  let accs4 ← stackAlloc 32
  storeU64 accs4 0 source
  storeU64 accs4 8 mint
  storeU64 accs4 16 dest
  storeU64 accs4 24 authority
  issue tokProg source mint dest authority amount decimals

def entry (input : Ptr) : SolanaM Unit := do
  SolanaM.require ((← rawLoadU64 input) == 5) Err.invalidAccountData
  let (src, mint, dst, owner, token, ix, _) ← Input.parseStrict5 input
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let amount ← rawLoadU64 ix.ptr
  SolanaM.require (amount != 0) Err.invalidInstructionData
  CPI.checkTokenProg token
  direct token src mint dst owner amount 6

end Examples.CheckedDeposit
