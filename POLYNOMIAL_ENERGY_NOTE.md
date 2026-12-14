# Integrated polynomial energies and quantitative detection of off-critical-line zeros

Royce Nathan Wells

## Abstract

For the centered Riemann xi zero divisor, the difference between two integrated reflected Appell energies is a shifted power-sum quadratic form. The form is strictly positive on every nonzero real polynomial if and only if RH, under inverse-square summability and infinitude of the upper divisor. The qualitative condition belongs to the classical family of Hankel moment criteria. We make the polynomial separation argument quantitative: a hypothetical nonreal inverse-rate node produces an explicitly constructed finite-degree witness, with an exponentially decreasing tail bound and a normalized negative eigenvalue estimate. This is a conditional detection result, not an unconditional proof of RH.

## 1. Divisor and energy definitions

Let \(F(q)=\xi(1/2+q)\), and index its distinct upper-half-plane zeros \(q\) with positive integer multiplicities \(m_q\). Write

\[
\lambda_q=-q^2,\quad a_q=\lambda_q^{-1},\qquad
\Theta(x)=\sum_{\operatorname{Im}q>0}m_q\operatorname{Re}(e^{-\lambda_q x}),\quad x>0.
\]

The formalization takes \(\sum m_q/|q|^2<\infty\) over the full centered zero divisor as an explicit input. Infinitude of the upper divisor is an additional input only for strict positivity in the forward direction. The existing spectral development establishes the integrability needed below; the quantitative argument uses \(\sum_{\operatorname{Im}q>0}m_q|a_q|^2<\infty\) and \(|a_q|\le 1\), as established there. The upper divisor is invariant under \(q\mapsto-\overline q\), which conjugates \(a_q\) and preserves multiplicity.

For \(p(z)=\sum_{k=0}^d c_kz^k\), with real coefficients, define

\[
A_p(x,t)=\sum_{k=0}^d c_k (xt)^k/k!,\qquad
S_\pm(x,t)=\tfrac12(A_p(x,t)\pm A_p(x,1-t)).
\]
\[
E_\pm(p)=\int_0^\infty x\Theta(x)\int_0^1 S_\pm(x,t)^2\,dt\,dx .
\]

Here \(E_+=E_2\) and \(E_-=E_6\) in the manuscript notation. The five-section realization places the two reflected Appell values on two axes; each signed root reading occurs in exactly three of the five four-axis sections. Summing the three copies and dividing by three recovers the original squared readings. This geometric reconstruction is an identity, not a restriction on zero locations. Since the theta weight need not be nonnegative in the hypothetical off-line case, the separate integrated quantities are not asserted nonnegative without a sign hypothesis.

## 2. Spectral form and classical Hankel connection

Subtracting the squared readings gives \(S_+^2-S_-^2=A_p(x,t)A_p(x,1-t)\). The beta integral cancels the factorials and the Laplace integral gives, for \(\operatorname{Re}\lambda>0\),

\[
\int_0^\infty x e^{-\lambda x}\int_0^1 A_p(x,t)A_p(x,1-t)\,dt\,dx
=\lambda^{-2}p(1/\lambda)^2.
\]

Indeed, for indices \(i,j\) the inner integral is \(x^{i+j}/(i+j+1)!\); integrating \(x^{i+j+1}\) produces \((i+j+1)!/\lambda^{i+j+2}\). The existing Lean development justifies exchange with the entire divisor under the stated summability hypothesis. Thus

\[
Q(p):=E_+(p)-E_-(p)=
\sum_q m_q\operatorname{Re}\{(a_qp(a_q))^2\}.
\]

Set \(\mu_k=\sum_q m_q\operatorname{Re}(a_q^{k+2})\). Then exactly
\[
Q(p)=\mathbf c^{\mathsf T}M_d\mathbf c,\qquad
M_d=(\mu_{i+j})_{0\le i,j\le d}.
\]
This is a shifted reciprocal-zero moment matrix, not a new positivity mechanism independent of classical moment theory. For the even entire function \(\Xi(t)=\xi(1/2+it)\), the zeros of its entire square-variable form \(Y(z)=\Xi(\sqrt z)\) are the rates \(\lambda_q\); the reciprocal powers in \(M_d\) are the corresponding shifted power sums. Grommer–Chebotarev theory already relates such Hankel forms to reality of the divisor (see [1], Theorem 10). Suzuki [2], Theorem 1.8, supplies related moment criteria for RH. The current in the broader manuscript is also classical: \( |F+F'|^2-|F-F'|^2=4\operatorname{Re}(F'\overline F)\), so away from zeros it has the sign of \(\operatorname{Re}(F'/F)\), as in Lagarias [3], Eq. (1.5).

If RH holds, each \(a_q\) is a positive real number. Then \(Q(p)\) is a nonnegative weighted sum of real squares, strictly positive for every nonzero polynomial because the infinite distinct nodes cannot all be roots of that polynomial. Conversely, the separation theorem below shows that even weak nonnegativity for every polynomial excludes every off-line zero.

## 3. Explicit finite-degree separation

**Theorem.** Assume the above summability and let \(b=a_{q_0}\) be nonreal. Put \(r=|b|/4\), and let \(\mathcal A\) be the finite set of distinct competing nodes \(a_q\notin\{b,\bar b\}\) with \(|a_q|\ge r\). Finiteness follows because weights are at least one and the squared mass is summable. Define

\[
G(z)=\prod_{a\in\mathcal A}(z-a)(z-\bar a),\quad
u=\frac{i}{bG(b)},\quad k=\frac{\operatorname{Im}u}{\operatorname{Im}b},\quad
H(z)=G(z)(\operatorname{Re}u-k\operatorname{Re}b+kz).
\]

Every coefficient is real. The construction gives \(bH(b)=i\), \(\bar bH(\bar b)=-i\), and \(H(a)=0\) for every competitor. Define
\[
D_b(z)=z(2\operatorname{Re}b-z)/|b|^2,\quad P_n(z)=H(z)D_b(z)^n .
\]
Then \(D_b(b)=D_b(\bar b)=1\), and, on the disk \(|z|\le r\),
\[
|D_b(z)|\le \frac{(|b|/4)(2|b|+|b|/4)}{|b|^2}=\frac9{16}.
\]
Let \(W=\sum_{q:a_q\in\{b,\bar b\}}m_q>0\),
\(T=\sum_{q:|a_q|<r}m_q|a_q|^2\), and choose any \(B\ge\sup_{|z|\le r}|H(z)|\) (for example \(B=\sum_j|[z^j]H|r^j\)). Then, for every integer \(n\ge0\),

\[
P_n\ne0,\qquad \deg P_n\le 2|\mathcal A|+1+2n,\qquad
Q(P_n)\le -W+B^2T(9/16)^{2n}.
\]

**Proof.** Each target node contributes exactly \(-m_q\), since its normalized value \(a_qP_n(a_q)\) is \(i\) or \(-i\). Each other exterior node contributes zero. For every interior node, the absolute value of its contribution is bounded by \(m_q|a_q|^2B^2(9/16)^{2n}\), using \(|\operatorname{Re}(z^2)|\le|z|^2\). Summation is valid by absolute convergence. The degree follows by counting the quadratic factors and the affine interpolant; nonzeroness follows from \(bP_n(b)=i\). This proves the estimate.

The slightly weaker estimate using \(m_{q_0}\) instead of \(W\) and the full squared mass \(\sum_q m_q|a_q|^2\) instead of \(T\) is the quantitative Lean declaration on this branch. Its bound \(B\) can be chosen on the entire unit disk. The sharper pair and degree statements above are proved mathematically here but not separately formalized.

## 4. A guaranteed deficit and normalized matrix certificate

If \(B^2T=0\) choose \(n=0\). Otherwise choose
\[
n=\max\left\{0,\left\lceil
\frac{\log(2B^2T/W)}{2\log(16/9)}
\right\rceil\right\}.
\]
Then \(Q(P_n)\le-W/2\). In particular the matrix of order
\(d+1\), where \(d=2|\mathcal A|+1+2n\), has a negative eigenvalue.

An absolute energy deficit alone is scale-dependent. To obtain a normalized certificate, put \(C=\sum_j|[z^j]H|>0\) and \(R=(1+2|\operatorname{Re}b|)/|b|^2\). The coefficient vector \(\mathbf c\) of \(P_n\), padded with zeros to degree \(d\), satisfies \(\|\mathbf c\|_2\le\|\mathbf c\|_1\le CR^n\) by polynomial convolution. The Rayleigh quotient therefore gives the scale-independent bound for this fixed monomial basis
\[
\lambda_{\min}(M_d)\le
\frac{Q(P_n)}{\|\mathbf c\|_2^2}
\le-\frac{W}{2C^2R^{2n}}.
\]
These constants depend on the hypothetical target and competing nodes; no uniform degree threshold or unconditional positivity claim is made. The matrix entries can in principle be evaluated from power sums without knowing a particular witness, but certifying their positivity at every size is still RH.

## 5. Formalization map and scope

- Integrated Appell identities and integrability: Theorem6_IntegratedFiveD4.lean.
- Complex Laplace expansion and exchange with the actual xi divisor: Theorem6_ThetaSpectrum.lean.
- Existing equivalence, explicit damping construction, and new quantitative total-mass estimate: Theorem6_ThetaResidualCriterion.lean.
- Advertised statements with their explicit hypotheses: Challenge.lean; matching proofs: Solution.lean.

The earlier CI checked the qualitative criterion. The new quantitative formalization requires a fresh build and Comparator check. Sections 3–4 give an ordinary mathematical proof of the stronger estimates. Their research originality relative to quantitative moment-separation methods remains a question for literature and expert review.

## References

[1] Á. Baricz and F. Štampach, The Hurwitz-type theorem for the regular Coulomb wave function via Hankel determinants, Linear Algebra Appl. 548 (2018), 259–272, especially Theorem 10. https://doi.org/10.1016/j.laa.2018.03.012

[2] M. Suzuki, Aspects of the screw function corresponding to the Riemann zeta-function, J. London Math. Soc., 108 (2023), 1448–1487, Theorem 1.8. https://doi.org/10.1112/jlms.12785

[3] J. C. Lagarias, On a positivity property of the Riemann ξ-function, Acta Arith. 89 (1999), 217–234. https://doi.org/10.4064/aa-89-3-217-234. Eq. (1.5) credits the earlier criterion to Hinkkanen.

[4] R. N. Wells, Contributions and the Riemann Hypothesis, manuscript, December 13, 2026 revision.


## Subsequent formal revision

See [FINITE_DEGREE_NOTE.md](FINITE_DEGREE_NOTE.md) for the new selected degree-bound statements and the explicit zero-data constant. The earlier note's verification descriptions refer to its original revision.
