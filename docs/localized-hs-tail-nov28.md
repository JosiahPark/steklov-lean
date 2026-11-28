# Localized Hilbert–Schmidt tails and a flat commutator obstruction

Research note, 2026-11-28. Targets: (7.2), (7.29). This is a classical operator-theoretic note and a reproducible numerical model, not a Lean certification or a proof of the concrete tetrahedron estimate.

## 1. Distinguish the defect pieces

The fixed-time comparison uses a decomposition of the intertwining defect of the form `K = F + Kτ`, with `K = AJ − JB` and `F = Kχ₁ + K(1−χ₂)` where `τ = χ₂ − χ₁`. The intended mechanism is that `F` is Hilbert–Schmidt, while the remaining piece is controlled by spatial separation and propagation. Check the exact cutoffs and domains against (7.21) of the manuscript before integrating this note into a formal interface.

## 2. Qualitative spectral tails are automatic after HS membership

**Lemma.** Let A and B be self-adjoint operators on separable Hilbert spaces H_A and H_B and F: H_B → H_A be Hilbert–Schmidt. Write P_M = 1_{[-M,M]}(A), Q_M = 1_{[-M,M]}(B). Then

- ||(I−P_M)F||_HS → 0;
- ||F(I−Q_M)||_HS → 0;
- ||F−P_M F Q_M||_HS → 0.

Proof: by the spectral theorem P_M and Q_M tend strongly to I. For an orthonormal basis (e_j) of H_B, each term ||(I−P_M)F e_j||² tends to zero and is bounded by ||F e_j||², a summable sequence. Dominated convergence proves the first assertion. Apply the first assertion to F* and Q_M to obtain the second assertion, using equality of the HS norms of an operator and its adjoint. For the third, expand F−P_M F Q_M = (I−P_M)F + P_M F(I−Q_M) and use the triangle inequality and ||P_M|| ≤ 1. This proof applies to continuous as well as discrete spectra.

The same proof works for uniformly bounded spectral multipliers converging strongly to zero (on the right, their adjoints must converge strongly to zero; this holds for spectral multipliers with bounded modulus and pointwise convergence). No quantitative decay rate follows from HS membership alone.

**Consequence for (7.29).** If the localized piece F has already been shown to be HS for the concrete operators, its two spectral tails vanish without further PDE estimates. The remaining obligations are HS membership, appropriate uniformity in geometric/cutoff parameters if required, and propagation for Kτ. Pointwise-in-parameter convergence must not be promoted to uniform convergence without justification.

### Uniformity criterion for families of localized defects

If the family of localized defects is relatively compact in the Hilbert–Schmidt norm, both tail limits above are uniform over the family (for fixed A and B). Indeed, choose a finite ε-net in its HS-norm closure. Strong spectral convergence gives small tails at each of the finitely many net points; multiplication by either orthogonal complementary projection has HS operator norm at most one, so every family member has tail at most ε plus the largest net-point tail. Let ε tend to zero. In particular, an HS-norm continuous family on a compact parameter space has uniform tails. Merely bounded HS norms are not enough. This is a sufficient criterion, not a proof that the tetrahedral cutoff family is relatively compact, and does not establish uniformity for varying spectral operators.

## 3. Why the full bounded defect cannot replace F

On the flat two-dimensional torus with normalized Haar measure, take B = sqrt(−Δ), η(x)=cos(x₁), K=[B,η]. For the normalized Fourier basis e_k, k ∈ Z²,

    K e_k = (|k+e₁|−|k|)/2 e_{k+e₁}
          + (|k−e₁|−|k|)/2 e_{k−e₁}.

Both coefficient sequences have absolute value at most 1/2 by the reverse triangle inequality. The shifts are unitary, so ||K|| ≤ 1. But for k=(m,0), m≥1, ||K e_k||²=1/2. Thus K is not HS, and neither is K(I−Q_M) for any finite M. Likewise (I−Q_M)K is not HS: for m>M+1 both output modes lie above M.

For the low-energy projection E_L=1_{[0,L]}(B), the row cutoff satisfies ||E_L K||_HS²=O(L²), since rank(E_L)=O(L²). This is compatible with failure of the full high-energy HS tail. In fact

    lim_{L→∞} L^{-2} ||E_L K||_HS² = π/4.

To see this, write the squared row norm as the sum over |k|≤L of [(|k−e₁|−|k|)²+(|k+e₁|−|k|)²]/4. Away from k=0, under scaling k/L, its limiting summand is (1/2) x₁²/|x|². The convergence is uniform on annuli δ≤|x|≤1 by Taylor expansion of the norm; the omitted inner disk contributes O(δ²) to the normalized sum using the bound 1/2 per row. Riemann sums followed by δ→0 yield (1/2)∫₀¹r dr∫₀^{2π}cos²θ dθ = π/4.

The numerical experiment in `scripts/nov28-flat-model` evaluates the exact row-cutoff expression using floating-point arithmetic. It also checks an unrelated rank-one HS example with a discontinuous input: for f=√2 1_{(0,π)}(x₁), F=g⊗f* with ||g||=1, the squared input tail is (4/π²) times the sum of 1/n² over positive odd n>M. Its asymptotic constant is lim M||F(I−Q_M)||²_HS = 2/π². This is illustrative, not a bound for tetrahedral defects.

## 4. Integration priorities

1. Establish actual HS membership of F from the separated harmonic/gluing kernels in (7.2), including domain and parameter issues.
2. Formalize the spectral-tail lemma for HS operators, independent of any finite-dimensional approximation.
3. Preserve separate propagation assumptions for Kτ in (7.29); do not assume the full K is HS or its full HS tail vanishes.
4. Do not increment the actual-operator ledger or label (7.29) proved on the basis of this note. This note contains no Lean declarations. Separate candidate modules in the combined distribution must be compiled and audited before promotion.
