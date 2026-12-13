# Reproducing the formalization

Install the toolchain pinned in `lean-toolchain` through Elan. Run `lake exe cache get` and `lake build` from the repository root. To check the submission declarations against the separate statement module, run `./scripts/verify-comparator.sh`.

Keep `Challenge.lean` limited to the mathematical statement surface and its definitions. Its imports come from Mathlib. Put proofs in the library and connect them to the corresponding statements in `Solution.lean`. Update `comparator.json`, the README, and `formalization.yaml` when a compared declaration or its hypotheses change.

The `sorry` placeholders in `Challenge.lean` are the statements Comparator checks. `Solution.lean` and its proof development must check without placeholders, and their audited axioms are `propext`, `Classical.choice`, and `Quot.sound`.
