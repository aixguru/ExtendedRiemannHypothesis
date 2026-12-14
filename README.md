# Explicit Degree Bounds for Integrated Polynomial Detection of Off-Critical-Line Zeros

Royce Nathan Wells. A focused revision of the integrated polynomial-energy development.

## Selected formal results

- `Wells.Submission.off_line_zero_degree_reversal_bound`: for a specified complete finite competing-zero window of size M and an upper bound T on the total squared inverse-rate mass, constructs a nonzero polynomial of degree at most 2M+1+2n. Its integrated energy difference is at most -m+B²T(9/16)^(2n), where B is explicitly defined from the supplied zero data and m is the target multiplicity.
- `Wells.Submission.off_line_zero_explicit_degree_witness`: fixes the damping exponent by the explicit natural ceiling N=ceil(2B²T/m), and gives a witness of degree at most 2M+1+2N with energy difference at most -m/2.
- `Wells.Submission.xiWindowConstant`: the explicit separation constant is selected for Comparator definition matching.

The complete-window condition requires that every competing inverse-rate node of magnitude at least one quarter of the target magnitude be supplied, excluding the target and its conjugate. Such a window exists under inverse-square summability. T may be a certified upper bound on the full squared inverse-rate mass; no exact evaluation of the infinite sum is required if an upper bound is known. The degree bound controls the order of the finite Hankel matrix needed to exhibit a negative quadratic form, namely degree plus one. It is data-dependent, not uniform over hypothetical zeros.

The [research note](POLYNOMIAL_ENERGY_NOTE.md) explains the mathematical derivation, the classical Hankel literature, and the sharper pair-specific and normalized eigenvalue estimates. The separate [degree-bound addendum](FINITE_DEGREE_NOTE.md) matches the new selected formal statements exactly and explains how the geometric estimate gives a logarithmic choice of exponent. The earlier RH equivalence and existential quantitative reversal are preserved in the proof development but are not selected. No unconditional RH proof or claim of established originality is made.

## Verification and resubmission

The prior commit ed853984769b24c73ff79db1e6e1e91e9daad593 passed GitHub CI and Palomar mechanical verification. The new degree-bound statements and their proofs require fresh checks. The original branches are preserved.

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

After successful checks, use the exact verified commit and comparator.json at the [Palomar submission form](https://submit.palomar-registry.org/).
