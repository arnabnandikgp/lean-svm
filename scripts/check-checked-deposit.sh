#!/usr/bin/env bash
# A successful run must produce both certificates and specialize the payment
# theorem to the generated object. A recognized refusal still fails this gate.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-deposit}" in
  deposit)
    example=Examples.CheckedDeposit
    name=deposit
    expected=d73097b1b5a31240f75b9c4912ccdf8eeb3bac91ed0717bf90b3e80ed091d86d
    ;;
  vault)
    example=Examples.VaultTransfer
    name=vault
    expected=24014ba536cda12df49fac2943c26c127b69e0dae8363aacb7187d46ad1b2650
    ;;
  *) echo "usage: $0 [deposit|vault]" >&2; exit 2 ;;
esac
lake build lean-svm cert-diagnostics "${example}Proof" "${example}Effect"
out=$(mktemp -d ".lake/build/checked-$name.XXXXXX")
echo "Transfer evidence in $out"
bin=.lake/build/bin
mod="${example}Proof"
fn="$example.entry"
so="$out/$name.so"
lake env "$bin/lean-svm" build "$mod" "$fn" --certify -o "$so"
hash=$(shasum -a 256 "$so" | cut -d' ' -f1)
test "$hash" = "$expected"
lake env "$bin/cert-diagnostics" "$mod" "$fn" "$so" | tee "$out/diagnostics.log"
for stage in 'supplied ELF' strict kernel.extern cell.spill cell.host emitted.spill emitted.host; do
  grep -Fxq "ok $stage" "$out/diagnostics.log"
done
lake env "$bin/lean-svm" certify "$mod" "$fn" --so "$so" --kernel-proof --jobs "${DEPOSIT_JOBS:-1}" \
  | tee "$out/proof.log"
cert=$(sed -nE "s/^kernel-proof PASS: (LsvmKernelCert_[0-9a-f]+)\\.certifiedElf_so for \\.so SHA-256 $hash$/\\1/p" "$out/proof.log")
[[ "$cert" =~ ^LsvmKernelCert_[0-9a-f]+$ ]]
grep -Fxq "kernel-outputs PASS: $cert.certifiedOutputs_so for .so SHA-256 $hash" "$out/proof.log"
path=$(sed -n "s/^certificate : //p" "$out/proof.log")
[[ "$path" == ".lake/build/cert-cache/$hash/"*"/$cert.lean" ]]
test -s "${path%.lean}.olean"
cat > "$out/Payment.lean" <<EOF
import $cert
import ${example}Effect
namespace CheckedPayment
open LeanSVM LeanSVM.Verify LeanSVM.Svm LeanSVM.Compiler.ExecutionContract $example
theorem paid {c metas signers data progId cpi linked returns z}
    (layout : Assumptions (instrStart c metas signers data progId cpi linked returns))
    (ran : ElfRan $cert.suppliedElf c metas signers data progId cpi linked returns z) :
    Paid (instrStart c metas signers data progId cpi linked returns) (machineSvmState z) :=
  machine_paid $cert.certifiedElf_so layout ran
end CheckedPayment
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "CheckedPayment."
EOF
LEAN_PATH="$(dirname "$path"):${LEAN_PATH:-}" lake env lean -DwarningAsError=true -R "$out" \
  -o "$out/Payment.olean" "$out/Payment.lean"
echo "Checked payment for SHA-256 $hash"
