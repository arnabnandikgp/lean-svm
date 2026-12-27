#!/usr/bin/env bash
# Check a positive, an ELF mismatch, and failures at separate compiler stages.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build cert-diagnostics lean-svm Examples.CertificateCases LeanSVM.Svm.CertSyscallProg
out=$(mktemp -d .lake/build/diagnostics.XXXXXX)
echo "Diagnostic evidence in $out"
bin=.lake/build/bin
example=Examples.CertificateCases
upstream=LeanSVM.Svm.CertSyscallProg

probe() {
  local mod=$1 fn=$2 want=$3
  shift 3
  local rc=0
  lake env "$bin/cert-diagnostics" "$mod" "$mod.$fn" "$@" >"$out/$fn.log" 2>&1 || rc=$?
  cat "$out/$fn.log"
  if [[ $rc != "$want" ]]; then
    echo "Unexpected status $rc for $fn, expected $want" >&2
    exit 1
  fi
}

lake env "$bin/lean-svm" build "$upstream" "$upstream.returnDataEntry" --certify -o "$out/return.so"
probe "$upstream" returnDataEntry 0 "$out/return.so"
grep -Fxq 'ok supplied ELF' "$out/returnDataEntry.log"
grep -Fxq 'ok strict' "$out/returnDataEntry.log"
if lake env "$bin/cert-diagnostics" "$upstream" "$upstream.returnDataEntry" /dev/null >"$out/different.log" 2>&1; then
  echo "Expected different bytes to fail" >&2
  exit 1
fi
grep -Fq 'supplied ELF differs' "$out/different.log" || { cat "$out/different.log"; exit 1; }

probe "$upstream" invokeEntry 2
grep -Fq 'unsupported sol_invoke_signed_c ' "$out/invokeEntry.log"
probe "$example" readReply 2
grep -Fq 'unsupported sol_get_return_data ' "$out/readReply.log"
probe "$example" compare 2
grep -Fq 'syscall=sol_memcmp_' "$out/compare.log"
probe "$example" helper 0
grep -Fxq 'ok cell.spill' "$out/helper.log"
for fn in returned helperReturn; do
  probe "$example" "$fn" 2
  grep -Fxq 'ok strict' "$out/$fn.log"
  grep -Fxq 'rejected cell.spill' "$out/$fn.log"
  grep -Fxq 'rejected cell.hostCalls' "$out/$fn.log"
done
