# Finding a certificate refusal

Build the diagnostic and the module that defines the entry point. For example

```sh
lake build cert-diagnostics Examples.CertificateCases
lake env .lake/build/bin/cert-diagnostics Examples.CertificateCases Examples.CertificateCases.compare
```

An optional third argument is an ELF file. The tool compares all its bytes to the output of the compiler with the default spill checks before reporting stage results. It only loads trusted local Lean modules, like the compiler itself.

* Exit 0 means the checks shown passed. It says nothing about omitted stages.
* Exit 2 means the compiler or an individual checker declined the program.
* A different status means the probe did not complete, including a supplied byte mismatch.

A lowering refusal can identify a particular node, function, basic block and statement. `shape` tests the external call operands. `abi` tests the stack calling convention. The kernel has a separate supported-call check. The diagnostic also runs independent checks of the normalized program for stack allocations. A rejected block may contain multiple statements. A syscall printed for that block is context, not a diagnosis of each statement.

Only the regular certificate command checks a generated theorem against an ELF. Always run it separately, even when a probe passes.

```sh
lake env .lake/build/bin/lean-svm certify MODULE ENTRY --so FILE --kernel-proof
```

Run `bash scripts/check-cert-diagnostics.sh` for the small controls. They do not require a validator or any external program.
