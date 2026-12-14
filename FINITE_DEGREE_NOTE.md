# Finite-degree separation: addendum to the integrated polynomial-energy note

Royce Nathan Wells

## Specified zero data

Use the notation of POLYNOMIAL_ENERGY_NOTE.md. Let b be a nonreal inverse spectral rate of an upper centered xi zero of multiplicity m>0. Let S be a supplied finite set of competing upper-zero indices, excluding the target pair, containing every other node a with |a|≥|b|/4. Put M=|S|. Inverse-square summability implies finiteness of this exterior window: each exterior index contributes at least (|b|/4)^2 to the finite squared inverse-rate mass, since multiplicities are positive integers. Let T be any certified upper bound for the full mass Σ m_q |a_q|².

Define the following constants entirely from these data:
\[
g=\prod_{a\in S}(b-a)(b-\bar a),\qquad
u=\frac{i}{bg},\qquad k=\frac{\operatorname{Im}u}{\operatorname{Im}b},\qquad
B=4^M\bigl(|\operatorname{Re}u-k\operatorname{Re}b|+|k|\bigr).
\]
Here products are indexed by the supplied zeros; repeated conjugate factors cause no difficulty. Exclusion of the target pair ensures g≠0.

## The selected finite-degree theorem

For every nonnegative integer n there exists a nonzero real polynomial p with
\[
\deg p\le 2M+1+2n,\qquad
E_2(p)-E_6(p)\le -m+B^2T(9/16)^{2n}.
\]
The proof constructs G(z)=∏(z-a)(z-\bar a), L(z)=Re(u)-k Re(b)+kz, H=GL, and p=H D_b^n, where D_b is the quadratic from the earlier note. On |z|≤1, all inverse nodes have modulus at most one and every quadratic factor has modulus at most 4, so |H(z)|≤B. At b and its conjugate the normalized values b p(b) and \bar b p(\bar b) are i and -i. Every competing exterior node is killed by G. On the interior disk |z|≤|b|/4 the damping polynomial has modulus at most 9/16. The full spectral sum is absolutely convergent. Summing the individual upper bounds gives the displayed estimate, using just the target multiplicity and the total mass upper bound T. Degree follows from the number of factors.

## Explicit degree limit and matrix dimension

The second selected theorem fixes the exponent
\[
N=\left\lceil\frac{2B^2T}{m}\right\rceil,\qquad d=2M+1+2N.
\]
Since \((9/16)^{2N}(N+1)\le1\), the error is at most m/2. Consequently there is a nonzero real polynomial of degree at most d with
\[
E_2(p)-E_6(p)\le -m/2.
\]
The shifted reciprocal-zero Hankel matrix of order at most d+1 therefore has a negative quadratic form (pad the witness coefficients with zeros). No unknown polynomial degree or existential tail constant enters d.

The ceiling above is intentionally conservative. The first selected theorem yields a much sharper degree bound if n is chosen directly from the geometric inequality:
\[
n=\max\left(0,\left\lceil\frac{\log(2B^2T/m)}{2\log(16/9)}\right\rceil\right)
\]
when B²T>0, and n=0 otherwise. It gives the same m/2 deficit. The logarithmic expression is a mathematical consequence of the selected geometric inequality; the direct ceiling is the separately selected Lean statement. The stronger normalized eigenvalue and pair-specific bounds from the earlier note remain prose results, not selected formal claims. Neither result is a numerical exclusion of off-line zeros or an unconditional proof of RH. The novelty of these explicit bounds relative to existing quantitative moment separation literature remains open to expert assessment.

## Verification status

New Lean proof source is provided. Until the new revision passes the pinned toolchain and Comparator, it is not independently verified. The previous qualitative and existential quantitative statements passed mechanical checks, which do not establish research priority.
