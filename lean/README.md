# Lean companion (partial formalization)

Lean 4.36.0 and Mathlib v4.36.0. The proof and audit sources here are copied exactly from the accompanying research paper; `MathOS/Epoch5Audit.lean` is the matching audit command dependency. The original verification script is retained as `original-verify.sh` for provenance (it expects the private project layout, so it will not work unmodified here).

A minimal standalone package is supplied for a fresh downstream replay, **not rerun in this release**. With elan and network access for the pinned dependencies, from this directory:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker TameGL2AndLocalDetection
```

The original author reported a successful kernel, axiom, and Epoch V audit in the source environment. Read each exact Lean statement, especially the three typed interfaces. The full mathematical claims of the manuscripts include written representation-theoretic and geometric inputs.
