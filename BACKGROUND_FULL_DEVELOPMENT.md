# Archived overview of the wider Theorem 6 development

This is the earlier README, preserved for historical context. Its three advertised statements are not the selected statements on the focused polynomial-energy branch.

Lean formalization of the contribution criteria in Theorem 6 of Royce Nathan Wells's manuscript *Contributions and the Riemann Hypothesis*, December 13, 2026 revision.

## Statements for independent checking

| Challenge declaration | Formal claim |
| --- | --- |
| `Wells.Submission.positive_current_iff_RH` | Given the unpaired classical Hadamard product for centered xi, positivity of the contribution current throughout the right half-plane is equivalent to Mathlib's Riemann hypothesis. |
| `Wells.Submission.all_residual_strict_order_iff_RH` | Under the stated summability and infinitude hypotheses for the xi zero divisor, strict ordering of the full integrated energies for every nonzero real polynomial is equivalent to the Riemann hypothesis. |
| `Wells.Submission.field_rates_iff_critical_line` | Given the analytic continuation of a number field's ideal-norm series, equality of the two readings' radial rates at every strip zero is equivalent to critical-line confinement for that field. The unit direction at the center is upward. |

`Challenge.lean` defines the quantities and states these results with deliberate proof placeholders. `Solution.lean` proves the same statements using the `Theorem6_*.lean` development. `formalization.yaml` records the manuscript, the exact Lean declarations, classical inputs, and AI assistance.

## Build and compare

Install Lean through Elan, then run:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

`lean-toolchain` and `lake-manifest.json` pin the environment. The Comparator script uses the bundled independent checkers from that toolchain. The archived Lean 4.19.0 build and axiom reports are in `verification.txt`, `verification_spacetime.txt`, and `verification_unit_radial.txt`. `SHA256SUMS.lean-4.19.0` records hashes for the archived source version.

The [Palomar submission form](https://submit.palomar-registry.org/) takes a full commit SHA and the path to `comparator.json`.

## Proof development

The Lean project verifies the number-field rate and reflection criteria and the overlap calculation in Royce Nathan Wells's Flower of Life construction and applies the five sections to the completed Pascal–Hasse state at one actual zero of Mathlib's `riemannZeta`.

## Reciprocal transfer on the overlaps

Each section omits one of the five axes. A signed root uses two axes and belongs to three sections. Each balanced triangle uses three axes and belongs to two sections. Matching a coordinate wherever two sections share it determines a unique common five-axis state. A root's orientation score against a reference agrees across all sections containing that root.

The reciprocal Pascal update advances the signed difference of the two routes by the triangle's cyclic permutation and preserves their sum. Each section distributes a root's seed across four triangles. The full Flower distributes it across six. With the same raw seed and reference restricted to each section, each shared triangle therefore contributes twice with a scale factor of 6/4. Lean proves at every step that the total of the five raw section outputs divided by three recovers both full Flower outputs. An orientation tie carries two half-weight lanes, and the identity applies to both.

## The two rates at the same zero

The two roots e₁ + e₅ and e₁ − e₅ read the existing components Y + Z and Y − Z, with Z the phase-2 minus phase-6 contrast. Both roots occur in the same three sections. Each of these sections carries the same pair of readings on the same radial path. The overlap count recovers the pair by dividing their raw sum by three.

Let ρ be any positive-height zero of Mathlib's `riemannZeta`. Write p = ρ − ½ and let m be the zero's multiplicity in the completed function. The radial path is p + tp/|p|. At the common event t = 0, Lean proves that the rates obtained from the five sections satisfy

$$
R_+-R_-=\frac{4(\operatorname{Re}\rho-1/2)}{m|p|}.
$$

`assembled_rates_at_actual_zero` verifies both rates on that clock at every Pascal–Hasse row depth. `assembled_rates_equal_iff_critical_line` characterizes their equality for an individual zero. `all_assembled_rates_equal_iff_RH` proves that equality at every positive-height zero is equivalent to Mathlib's Riemann hypothesis.

## Theorem 6 over every number field

For each number field K the proof uses the analytic continuation of its own Dedekind zeta series. The Lean input `IsContinuation K Z` specifies exactly two properties. The function Z is holomorphic off 1, and at each s with Re(s) > 1 its value is the sum of N(I)^(−s) over the nonzero integral ideals of the ring of integers of K. The unit ideal gives Re(Z(2)) ≥ 1. The identity theorem then gives uniqueness away from the pole and excludes an identically zero germ there. Each strip zero has a well-defined positive finite multiplicity. The classical existence of the continuation is the analytic input to this characterization.

At a strip zero ρ, the functions read by the five sections are the two components of `readings Z ρ`. These are built from the actual values of Z and its complex derivative along the same path. The original `stateOf`, the signed roots e₁ ± e₅, and the same division by three are used for all fields. Multiplication by a locally nonvanishing holomorphic completion factor preserves both derivatives at the zero.

Write p = ρ − ½ = x + iy and m for the zero's order. For p ≠ 0, the unit radial direction yields R₊ − R₋ = 4x/(m|p|). At a real off-center zero the absolute gap is 4/m. At p = 0 the path takes the upward unit direction and both rates are 2/m.

For p* = −conj(p), the signed reflection reading H equals Im(p²) off the real axis and Re(p − p*) on it. With κ(0) = 1 and κ(y) = y elsewhere, the exact identity is 2H(p) = m|p|κ(y)(R₊ − R₋). The squared reflection sum is twice the sum of w(p)H(p)² with positive weights. Every compact rectangle δ ≤ Re(ρ) ≤ 1 − δ and |Im(ρ)| ≤ T with δ > 0 and T ≥ 0 has finitely many zeros. The T = 0 case tests the real interval.

| Verified declaration | Statement |
| --- | --- |
| `radial_rates_off_center` | Gives both signed radial rates computed from the five sections. |
| `central_zero_rates`, `real_off_center_gap` | Gives the common central rate and the absolute gap at every other real zero. |
| `reflection_from_five_rates` | Recovers the signed reflection reading from the two rate derivatives, including at the center. |
| `recovers_original_sum` | On a fixed set away from height zero the extended sum equals the manuscript's original sum. |
| `field_windows_iff_extendedRH` | Vanishing of the window sums is equivalent to critical-line confinement for K. |
| `all_number_fields_iff` | Equality of the two rates at every strip zero in every field is equivalent to ERH for every number field. |

The field-specific analytic definitions are in `Theorem6_DedekindGerms.lean`. The number-field rates, window sums and ERH equivalences are in `Theorem6_FiveD4_NumberFields.lean`. The conclusions are equivalences. None of the hypotheses on the analytic continuation specifies a location for its zeros.

## Reduced shares and a sufficient test at positive heights

`Theorem6_ForwardRateCheck.lean` uses the same phase coordinates, signed roots, current and field-specific ideal series. `phase_shares_are_energy_ratios` identifies the two reduced shares with the original normalized route energies wherever the total energy is positive. Each share lies in [0, 1], and their sum is one at every input (`phase_shares_mem_unitInterval` and `phase_shares_sum`). At every zero they are exactly one half, including at a multiple zero. At a zero of multiplicity m the two share derivatives in direction v are Re(v)/m and −Re(v)/m. `mirror_at_same_zero` holds the zero fixed and reflects the direction. This interchanges the two signed root derivatives.

For F = G ζ_K, with G holomorphic and nowhere zero in the open strip, write J(s) = (Re(s) − ½)(|F + F′|² − |F − F′|²). `inward_witness` shows that an off-line zero would give a strictly negative value of J arbitrarily near it at the same height. `conjugation_of_ideal_series` derives conjugation symmetry for ζ_K from its own series and uniqueness of continuation. `all_heights_from_positive_rational_tests` proves that J(a + ib) ≥ 0 for all rational a, b with 0 < a < 1 and b > 0 implies rate equality at every strip zero. Continuity treats the real axis. Conjugation treats negative heights. The sign inequality is a hypothesis of this theorem.

## The difference between the two phase shares at the same height

`Theorem6_ContributionOrdering.lean` verifies that the two five-section root readings differ by twice the signed phase-share contrast, U = C₂ − C₆, at every input. The reciprocal transfer preserves the lane total and carries the signed contrast from the corresponding source lane at every depth. The ordinary Riemann state with its exact tail gives the same normalized contrast throughout the strip at every depth.

For every number field and any strip zero ρ of multiplicity m, the horizontal derivative of U is 2/m, also after multiplication by any analytic factor nonzero at ρ. Phase 6 dominates immediately to the left and phase 2 immediately to the right at the same height. Set V(s) = (Re(s) − ½)U(s). For all sufficiently small h > 0, `two_probes_enclose_half` proves that V(ρ − h) and V(ρ + h) are both nonnegative exactly when |Re(ρ) − ½| ≤ h. `shrinking_probes_iff_radial_rates` proves that both inequalities hold at arbitrarily small displacements exactly when the two radial rates agree at that zero.

`Theorem6_PascalHeadContributions.lean` checks the finite sums in (21) with the manuscript's actual completion factor and the exact arithmetic tail. `full_current_at_every_depth` decomposes the signed ξ current into its head, true tail and two mixed products at every point of the open strip, for every depth. `outward_iff_tail_and_mixed` gives the exact inequality on those terms. At s = ½ + 4i, the full ξ function gives two shares of ½. At least one of its first two completed heads has nonzero signed current. For that head the exact tail current and the two mixed products sum to the negative of its current. At height 4 some rational horizontal input in the open strip has a negative oriented phase-share difference for at least one of these heads. The sign at every test point of (33e) remains a premise of the sufficient criterion.

## The local equivalence and the choice of completion

`local_contribution_iff_extendedRH` quantifies (33f) over every strip zero. The oriented phase-share difference V is nonnegative at both probes at arbitrarily short horizontal displacements from every zero exactly when the extended hypothesis holds for that field.

The sign test at every rational-coordinate input in (33e) is sufficient and depends on the chosen completion. Multiply the completed function F by exp(c(s − ½)²), for c real. The multiplier is holomorphic, is nowhere zero and respects the reflection and conjugation of the completion. Every zero and both radial rates there are preserved. Away from zeros, the signed current divided by 4|F|² gains exactly 2c(Re(s) − ½)², using the squared amplitude of the corresponding completion in each denominator. `opposite_order_at_a_rational_input` applies this calculation to the actual continuation of the field's ideal series and gives opposite signs for two choices of c at one positive rational test input. `xi_share_order_at_three_quarters_plus_i` gives a specific input for the ordinary ξ function, where the two choices put the phase-2 normalized share on opposite sides of one half. The experiment uses the freedom in the completion permitted by (33e). The usual fixed completion requires its own proof of the sign at every test point.

## Fixed completions and the signed Pascal remainder

`Theorem6_FixedCompletion.lean` takes the absolute discriminant and the real and complex places from the number field. The completion is s(s − 1)|disc(K)|^(s/2) Γℝ(s)^r₁ Γℂ(s)^r₂ ζ_K(s)/2. Lean proves that its factor is analytic and nonzero in the open strip, preserves every strip zero and the two radial rates there, and respects conjugation. For ℚ, nonzero ideals are indexed by their positive integer norm. Their sum gives Mathlib's `riemannZeta`, and the completion agrees with the manuscript's ξ. The rational sign test for the fixed completion implies the rate criterion for each field.

`Theorem6_CurrentCertificate.lean` controls the signed current of the full ξ at any individual point in the open strip. Take a closed disk of radius r > 0 within the strip and a majorant M on that disk for |L(u)| Γ(Re(u)) / |Γ(u)|. A finite M exists by compactness. At depth N, put A = 2^(−N)M and B = A/r. The true completed remainder has absolute value at most A, and its derivative at the center has absolute value at most B. The error in D between the full function and the finite completed head H_N is at most 4(|H_N′|A + |H_N|B + AB), including both mixed products. Multiplication by |Re(s) − ½| gives the error in the outward signed current. At any point with strictly positive or negative full current, this enclosure eventually certifies the sign. A theorem proves ordinary RH from the exclusion of negative certificates at all positive rational test inputs. It retains that exclusion as a hypothesis.

`Theorem6_LocalOutwardOrdering.lean` proves strict outward ordering in a whole open rectangle around every actual ξ zero on the critical line, including at nearby heights. The real part of the reduced F/F′ chart vanishes on the axis and increases horizontally in that rectangle. The result also applies to multiple zeros. For the fixed Dedekind completion of an arbitrary field, the same argument uses its ordinary functional equation as an analytic input. This includes a central zero at height zero.

## The all-degree Appell contribution in the longer manuscript

`Theorem6_AppellContribution.lean` checks the exact Pascal–Beta formulas in Sections 104 and 105. On the degree-n monomial, the difference of the two energies divided by their sum is 1/binomial(2n,n). The margin against phase 6 measured relative to phase 2 is 2/(binomial(2n,n)+1). These identities use the same completed theta moment for both orientations, and apply whenever that moment is nonzero. Positive moments give a positive monomial margin at every degree, with no uniform positive lower bound. In particular a single strictly damped finite-dimensional operator cannot reproduce both energies for all degrees. The retained analytic information is essential to such a comparison.

The first shifted Schur residual is p(y) = y − c, where c = m₂/m₁. At internal scale x = 2c, its Appell image is purely odd under reflection. Its reflected inner product at that scale is −c²/3. With the full theta weight retained, the integral is exactly m₃ − m₂²/m₁. In every degree, Lean also verifies that the Laplace integral of the reflected Appell profile, including its factor x, against exp(−rate·x) equals |p(1/rate)|²/rate² for real polynomial coefficients. For a nonzero polynomial with a positive root, the reflected inner product is negative at some scale. The exact integral against an individual positive exponential weight gives a square. An all-order proof for the actual theta function requires the coupled arithmetic to yield the integrated sign.

## The full five-D₄ feedback ledger

`Theorem6_FullFlowerTransfer.lean` works with the complete family of local states. Each triangle keeps both orientation lanes. Each lane retains the stationary seed and a permutation of that seed. The recorded permutation at each time can vary. Lean proves that the reciprocal update conserves the quadratic norm, the recorded route recovers the seed, and the five sections reconstruct every lane with zero residual. In the feedback build each root enters four triangles per section and six in the full Flower, with two lanes per triangle. The corresponding factors are 1/8 and 1/12. Each triangle occurs in two sections, so dividing the raw section sum by three gives the full lane. For a positive seed the forward magnitude in each lane exceeds the magnitude of the signed return.

`replay_full_flower.py` independently updates the five sections using the original feedback program and its archived inputs. It checks all 40 roots, 80 triangles and both orientation lanes. Across 29 runs and 635 frames, including 605,845 site frames, the reconstructed states, reference choices and archived exact center and mean agree. Reversing the recorded local permutations recovers the initial state. The maximum reconstruction residual is zero. The executable replay uses Python and NumPy.

For each entry with directed value vᵢ, the gross contribution is Σⱼ |vⱼ| and the share is |vᵢ| / Σⱼ |vⱼ|. Lean proves every share lies between zero and one and all shares sum to one when the gross total is positive.

## The Appell integral from the two signed root readings

`Theorem6_IntegratedFiveD4.lean` puts the Appell value and its reflected value on the two axes of the signed roots. Reflection fixes the even root and negates the odd root. Summing the squared root readings across all five sections and dividing out their three copies preserves both energies. With the nonnegative theta density of Section 104, each separately integrated energy is nonnegative (`integratedEnergies_nonneg`). When both energy densities are integrable, the full reflected form is their signed difference E₊ − E₋ (`integratedDifference_eq_energy_difference`).

The two-root Appell lift sets the other three coordinates to zero and uses the two signed root readings directly. Its residual is a polynomial from the shifted moment form. The Flower reconstruction residual is the difference between the assembled and retained lane states. The full Flower comparison below computes the Appell energy difference from the complete overlap ledger.

`Theorem6_ThetaSpectrum.lean` checks the integral for every real-coefficient polynomial. For a centered positive-height ξ zero q with multiplicity m, write λ = −q² and a = 1/λ. The full form is the sum of m Re[(a p(a))²] over the upper zero divisor. Lean proves the complex exponential moment integral and justifies the exchange of the integral with the infinite sum. `xi_full_theta_spectral_form` takes the classical summability of m/|q|² over the ξ divisor as an explicit input.

Same-height reflection sends a to its conjugate and preserves multiplicity. In the expansion of the signed difference Qθ[p], the term for a distinct mirror pair is 2m[(Re(a p(a)))² − (Im(a p(a)))²]. The two-rate example in `critical_strip_pair_fails_first_residual` has theta density 2 exp(−1023x/16) cos(4x). Lean verifies that this weight is negative at x = π/4 and positive at x = π/2. Its negative first Schur comparison therefore concerns a signed test weight. Section 104 uses a nonnegative completed density. Strict dominance in that section means E₊(p) > E₋(p) for every required residual p.

## The canonical kernel and the all-residual comparison

`Theorem6_ThetaKernel.lean` identifies the transform of the zero-divisor heat trace with the manuscript's logarithmic derivative H′(s)/H(s) at s = q² > 0, where H(s) = F(√s)/F(0) and F is the centered ξ function. It starts from the ordinary Hadamard product as an explicit input. Pairing q and −q cancels the genus-one exponentials. Evenness removes the remaining exponential prefactor. The product and derivative converge locally, and Lean verifies the equality with the full heat integral on the positive real axis.

`Theorem6_ThetaResidualCriterion.lean` uses the same five-section energies and the complete ξ divisor. The weighted Appell energies are individually integrable at every degree. For a hypothetical off-line zero, its inverse rate a is nonreal. The proof constructs a real polynomial with a p(a) = i. Reflection gives the conjugate value −i at the conjugate inverse rate. The polynomial vanishes at all other inverse rates of magnitude at least |a|/4. A real quadratic equal to one at the pair and of magnitude at most 3/4 on the smaller disk bounds the contribution of the remaining infinite sum. A sufficiently large power preserves the pair and makes E₊(p) < E₋(p) after the full integral. `off_line_zero_yields_reversed_energy_order` proves this implication using the actual spectral sum.

Conversely, critical-line confinement makes every inverse rate real, so the difference of the two energies is a sum of weighted real squares. Infinitely many distinct inverse rates guarantee a nonzero term for each nonzero polynomial. The equivalent strict-order criterion uses classical inverse-square summability and infinitude of the upper ξ divisor as explicit inputs. Its necessity needs only the summability input. For complex residual coefficients, the two real-coordinate energy magnitudes add in each phase, so the strict ordering extends to every nonzero pair of coordinates. The unconditional ordering for every residual is the remaining critical-line assertion.

## The full Flower comparison after theta integration

`Theorem6_FullFlowerTheta.lean` encodes the reflected Appell sample in the full Flower through the constant and axial modes. Write a = (f(t) + f(1−t))/2 and b = (f(t) − f(1−t))/2. Each signed root r receives the amplitude a + b(r · (1,1,1,1,1)). The 80 triangles are the ten triples of axes with eight sign assignments each. Both orientation lanes use their shared root amplitudes. Each lane takes one reciprocal turn and is reconstructed from the five sections before its two squared readings are summed. The result is independent of the choice of clockwise or counterclockwise turn in each lane. The triangle indices agree with all 80 triangles of the original feedback program.

After the common normalization, the two squared readings are a² + b²/2 and 3b²/2. Reflection fixes a and reverses b. Using the actual ξ theta kernel, formal integration yields F₊ = E₊ + E₋/2 and F₋ = E₋ + E₋/2. Their difference agrees exactly with the Appell comparison. Both original energies are recovered from the full ledger as E₊ = F₊ − F₋/3 and E₋ = 2F₋/3. Consequently strict majority of the full ledger is equivalent to strict majority of the Appell contribution whenever the energy budget is positive.

This equality uses signed analytic amplitudes for the root inputs. Each contribution is a squared magnitude. For the linear residual y − c with c > 0, Lean exhibits opposite signed amplitudes in a mixed triangle at scale 2c. The positive-seed ordering of the original feedback program uses nonnegative seed amplitudes in every lane. Applying it to the analytic lift would require an additional sign argument. With the manuscript's nonnegative density and the classical facts on the ξ divisor, the full-ledger strict-majority statement for all nonzero residuals is equivalent to the Riemann Hypothesis.
