#!/usr/bin/env bash
# Check a positive, an ELF mismatch, and failures at separate compiler stages.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build cert-diagnostics lean-svm Examples.CertificateCases LeanSVM.Svm.CertSyscallProg \
  LeanSVM.Compiler.MeaningTcb LeanSVM.Svm.ElfStepBridge Tests.ReturnWindow Tests.ReplayBatch \
  LeanSVM.Verify.CheckedTransfer Tests.FourSeedTable Tests.ReplyCheck Tests.LogData Tests.OutputStatement Tests.ForwardPieces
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

# The invoke syscall has a proof rule. This fixture still lacks a
# proof of the bytes it passes to the called program.
probe "$upstream" invokeEntry 0
grep -Fxq 'ok kernel.extern' "$out/invokeEntry.log"
rc=0
lake env "$bin/lean-svm" certify "$upstream" "$upstream.invokeEntry" --kernel-proof --jobs 1 \
  >"$out/invoke.kernel" 2>&1 || rc=$?
if [[ $rc != 1 ]] || ! grep -Fq 'is not shown to read only memory the program may show' "$out/invoke.kernel"; then
  cat "$out/invoke.kernel"
  exit 1
fi
probe "$example" readReply 2
grep -Fq 'unsupported sol_get_return_data ' "$out/readReply.log"
lake env "$bin/lean-svm" build "$example" "$example.binaryEvent" -o "$out/event.so"
probe "$example" binaryEvent 2 "$out/event.so"
grep -Fq 'unsupported sol_log_data ' "$out/binaryEvent.log"
if lake env "$bin/lean-svm" certify "$example" "$example.binaryEvent" --so "$out/event.so" --kernel-proof >"$out/binaryEvent.kernel" 2>&1; then
  echo "Unexpected proof for binary logs. Review the supported-call boundary." >&2
  exit 1
fi
grep -Fq 'Strict lowering certification failed' "$out/binaryEvent.kernel"
probe "$example" compare 2
grep -Fxq 'ok strict' "$out/compare.log"
grep -Fq 'unsupported sol_memcmp_ ' "$out/compare.log"
# A lowering-only change must leave the original compatibility ELF intact.
grep -Fq 'bytes=472 sha256=500fe8f22acef40813c1f2781d283ea280fbf09d23d7d01d3209a7e9f8355914' "$out/compare.log"
if lake env "$bin/lean-svm" certify "$example" "$example.compare" --kernel-proof >"$out/compare.kernel" 2>&1; then
  echo "Unexpected proof for comparison. Review the supported-call boundary." >&2
  exit 1
fi
grep -Fq 'kernel-proof FAIL (Examples.CertificateCases.compare): unsupported syscall' "$out/compare.kernel"
probe "$example" helper 0
grep -Fxq 'ok cell.spill' "$out/helper.log"
for fn in returned helperReturn; do
  lake env "$bin/lean-svm" build "$example" "$example.$fn" --certify -o "$out/$fn.so"
  probe "$example" "$fn" 0 "$out/$fn.so"
  for stage in strict cell.spill cell.host emitted.spill emitted.host; do
    grep -Fxq "ok $stage" "$out/$fn.log"
  done
  lake env "$bin/lean-svm" certify "$example" "$example.$fn" --so "$out/$fn.so" --kernel-proof \
    | tee "$out/$fn.kernel"
  hash=$(shasum -a 256 "$out/$fn.so" | cut -d' ' -f1)
  grep -Eq "^kernel-outputs PASS: LsvmKernelCert_[0-9a-f]+\\.certifiedOutputs_so for \\.so SHA-256 $hash$" "$out/$fn.kernel"
  grep -Eq "^kernel-proof PASS: LsvmKernelCert_[0-9a-f]+\\.certifiedElf_so for \\.so SHA-256 $hash$" "$out/$fn.kernel"
done
