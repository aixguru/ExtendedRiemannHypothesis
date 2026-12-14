# Integrated Polynomial Energies and Quantitative Detection of Off-Critical-Line Zeros

Royce Nathan Wells. A focused Lean formalization and companion research note extracted from *Contributions and the Riemann Hypothesis* (December 13, 2026 revision).

## Advertised results

| Challenge declaration | Mathematical content |
| --- | --- |
| `Wells.Submission.all_residual_strict_order_iff_RH` | Given inverse-square summability and infinitely many upper centered xi zeros, strict dominance of the first integrated Appell energy over the second for every nonzero real polynomial is equivalent to Mathlib's RiemannHypothesis. |
| `Wells.Submission.off_line_zero_quantitative_reversal` | Given inverse-square summability and any upper off-line zero, a real polynomial family preserves the negative target contribution and bounds the remaining contribution by an explicit factor (9/16)^(2n) times the total squared inverse-rate mass. |

The [research note](POLYNOMIAL_ENERGY_NOTE.md) gives the full definitions, exact spectral and Hankel representations, polynomial construction, degree bound, and normalized matrix consequence. The comparator selects only the integrated-energy result family. The classical current and number-field radial identities are not advertised results here. The wider development remains intact as background in the repository and on the original theorem-6-palomar branch.

The equivalence is conditional on the explicitly stated classical divisor inputs, not a proof of RH. The quantitative result is conditional on a hypothetical off-line zero, not a numerical exclusion of such zeros.

## Prior literature and contribution

The underlying all-order positivity is a shifted reciprocal-zero Hankel criterion in the tradition of Grommer and Chebotarev; see Baricz and Štampach, [Linear Algebra Appl. 548 (2018), 259–272](https://doi.org/10.1016/j.laa.2018.03.012), Theorem 10. See also Suzuki, [Aspects of the screw function corresponding to the Riemann zeta-function](https://doi.org/10.1112/jlms.12785), Theorem 1.8, for another moment criterion. The current identity in the larger development reformulates the classical criterion discussed by Lagarias, [Acta Arith. 89 (1999), 217–234](https://doi.org/10.4064/aa-89-3-217-234), Eq. (1.5), attributed there to Hinkkanen.

The contribution investigated here is the exact integrated Appell-energy representation and a constructive, quantitative separation estimate with a finite-degree witness. No claim of priority is made for the underlying moment criterion or without a broader literature comparison.

## Build, verification, and submission

Install the pinned Lean toolchain through Elan and run:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
```


The earlier commit 0183f3c5094ec16a61408fc92cec7a14d99ca053 passed [GitHub CI](https://github.com/aixguru/ExtendedRiemannHypothesis/actions/runs/49174402856). Its qualitative integrated-energy equivalence is preserved. The new quantitative declaration and focused comparator require a fresh successful build and comparator run on this revision. Archived Lean 4.19.0 reports and checksums describe an earlier source snapshot and must not be interpreted as validation of the new quantitative result.

The stronger pair-specific tail, explicit degree bound, and normalized eigenvalue bound in the companion note are mathematical derivations, not yet separately formalized in Lean. The advertised quantitative declaration uses the weaker total-mass, single-target estimate.

Submit the exact checked commit to the [Palomar submission form](https://submit.palomar-registry.org/) with comparator path `comparator.json`. A new submission is distinct from a registration. Human peer review and research novelty are not established by kernel checking.
