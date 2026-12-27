# Binary event checks

Run `bash scripts/check-cert-diagnostics.sh` with the pinned Lean toolchain. Two entries in [CertificateCases](CertificateCases.lean) use the no-rodata path.

| Entry | Bytes | Action |
|---|---:|---|
| `binaryEvent` | 440 | Log a single field containing three bytes at the input address. |
| `copyEvent` | 488 | Copy 32 input bytes into an allocated buffer, write the address and length, then log the field. |

The script requires the expected digest, successful strict lowering, a check against the supplied file and both kernel statements for each entry. The [output statement](../LeanSVM/Svm/ElfStepBridge.lean) includes the ordered modeled log on success. Run [EventFields](../Tests/EventFields.lean) and [ReplySites](../Tests/ReplySites.lean) with `lake build Tests.EventFields Tests.ReplySites` for the acceptance boundaries.

## What the compiler must know

* For a copy, the length must be constant at the call. The destination must fit an allocated region outside the live frames and below the reserved stack cell. Every source byte must be visible. The runtime's overlap error remains a refusal.
* For a binary log, a local scan follows at most 16 address and size pairs. The checker must establish visibility of each descriptor and of every referenced payload byte. A later call or overlapping store can invalidate those facts. A descriptor table in a different block from its allocation can require additional evidence.
* The stack-cell proof compares the two executions with different hidden bytes. A successful copy writes the same bytes to the same destinations. A log observes equal fields. Neither rule allows the hidden bytes to influence the result.

The witness generator currently handles a copy followed by further work and a terminal binary log. These certificates assume the modeled host, including readable mapped slices. They give no automatic data-length certificate, log budget, validator log-retention guarantee, proof of a caller's event schema, or claim about reverted logs.
