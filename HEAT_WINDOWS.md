# Gaussian scores for local prediction

The [score-window algorithm](SCORE_WINDOWS.md) needs a bound on the
**mean** score gap under independent signs. This allows a Gaussian
comparison. We generate the mask from independent normal variables,
then use the first-order correlations as coordinates of the labels.
The Gaussian variables are only a proof device.

Let A be any random mask on m labels, c its inclusion probabilities
and p the winner marginals for the actual order prior. Set

    s = E rank(A) − c·p,       D = log(2m/N).

Here and below log in this note is natural. Suppose we have a list
of N ≥ 1 centres, each with Bayes error at least q given the preceding
centre bits, for a fixed constant q>0.

**Lemma.** For any fixed δ>0, if s ≤ c₀ N/D^(5/2), we can predict
at least c₁ N labels with mean bit error at most δ/2 per retained
label. We only sort disjoint blocks of size at most 2m/N. Constants
may depend on q and δ. The law need not be the actual prefix law.
Fixing these labels changes the exact residual answer by at most
one more bit per error, by [one-fixing](SCORE_WINDOWS.md#a-sharper-consequence-for-arbitrary-matroids).

## 1. Put the labels in Euclidean space

Generate the centre bits in order by thresholding successive independent
standard normals at their conditional quantiles. Generate the remaining
mask using an extra independent normal. Write Z for this normal vector,
fᵢ(Z) for the mask bits and vᵢ=E[Z fᵢ(Z)]. Each vector has norm ≤1
by projection. Centre vectors have pairwise distance at least a fixed
a>0. Indeed the coordinate of each centre in its own innovation is
E φ(Φ⁻¹(P)), where P is its conditional probability of one, using an
upper tail. Earlier centres have zero there. Here φ and Φ denote the
standard normal density and distribution function. The function of
P is concave (its derivative is −Φ⁻¹(P)), hence at least
2φ(0) min(P,1−P). Take a=2φ(0)q.

Keep the radius-a/4 balls of size ≤2m/N. They are disjoint and
at least N/2 remain. For a small fixed τ>0 put

    K = (4/a) log(16m/(τN)),    M = 1/(8K),    h = M N/m.

For i in a retained ball of centre j let wᵢ=M exp(−K‖vᵢ−vⱼ‖)
and uᵢ=wᵢ eⱼ with distinct orthogonal unit vectors for the centres.
Else set wᵢ=0 and uᵢ=0. Thus W=∑ wᵢ ≥ MN/2. We will compare the
scores cᵢ+√t ⟨uᵢ,Y⟩ to the original mask, with Y standard normal.

## 2. A short Gaussian interpolation

Write H(x)=max_basis x(B). It is convex and 1-Lipschitz in the
sum norm. As in [Gaussian comparison](GAUSSIAN_CUT.md#a-comparison-principle-for-matroid-bases)
it is submodular on the coordinate lattice by the greedy rank integral,
and adding a constant shifts its value by rank times that constant.
Consequently after independent Gaussian smoothing its Hessian is a
graph Laplacian. The row sums are zero, and mixed entries are
nonpositive by applying submodularity to small rectangles.

For 0 ≤ z ≤ t ≤ 1/2 define

    Fᵢ(z,x) = E fᵢ(x + √(1−z) Z),
    Vᵢ(z) = ∇Fᵢ(z,√z X),

using a fresh standard normal vector X. F solves the backward heat
equation ∂_z F=−ΔF/2. In particular E Vᵢ(z)=vᵢ by convolution
and differentiation at zero.

We need a dimension-free tail estimate. The Hessian of Fᵢ in x
has Frobenius norm at most √2/(1−z) ≤ 3. Indeed its entries are
the expectations against (Z_j Z_k−1[j=k])/(1−z) by differentiating
the Gaussian density. The off-diagonal products for j<k and the
diagonal polynomials divided by √2 are orthonormal, so Bessel's
inequality gives the bound.

For every integer r≥1,

    (E ‖Vᵢ(z)−vᵢ‖^(2r))^(1/(2r)) ≤ C √(zr).                   (1)

To verify this, subtract an independent copy using Jensen. Rotate
X to that copy along X cos b+X' sin b for 0≤b≤π/2. Its velocity is
an independent standard normal at each b. Integrate the derivative
of the gradient along this path and use the triangle inequality in
L^(2r). For a matrix T applied to an independent standard normal,
the norm in L^(2r) is bounded by √(2r) times its Frobenius norm,
by summing the squared row projections in L^r and using the scalar
normal moments. The extra chain-rule factor is √z. This proves (1).

Take ε=τ/(100K) and t=c₂ ε²/log(16m/(τN)) for a sufficiently
small absolute c₂. For each i and each z≤t the event that
‖Vᵢ(z)−vᵢ‖>ε has probability ≤(τN/m)² by (1) and Markov with
r=⌈2 log(16m/(τN))⌉. Call such labels bad at that point.

## 3. Pay for the bad labels separately

Set dᵢ=τ(wᵢ+h), with 0<τ<1. For two good labels we have

    ‖uᵢ−uⱼ‖² ≤ ‖Vᵢ−Vⱼ‖² + dᵢ² + dⱼ².                         (2)

Write l=‖vᵢ−vⱼ‖. At l≥4ε the gradient distance is at least l/2.
Within a ball the weights are 1/8-Lipschitz, and for l<4ε
their difference is at most 4Kε times the larger weight, covered
by its d. Between distinct retained balls l≥a/2 and 2M≤l/2.
If only i belongs to a retained ball, its weight is at most
τh/16+l/8 by comparison to the boundary value. For l≥4ε use
(x+y)²≤2x²+2y². For l<4ε the exponential formula bounds the
weight by (τh/16) exp(4Kε) ≤ τh/8. Two outside labels cost zero.

With U having rows uᵢ and independent standard normals G,Y, put

    Ψ(z) = E H(F(z,√z X) + √z diag(d)G + √(t−z) UY).

Write H_z for H averaged over the two added noises. At 0<z<t
differentiate the Gaussian densities. The covariance derivative
gives ∂_z H_z = (diag(d²)−UUᵀ):∇²H_z/2, with colon denoting
entrywise inner product. Differentiating the law of √z X adds
half the spatial Laplacian of H_z composed with F. Its first
derivative terms cancel ∂_z F by the backward heat equation.
The remaining Hessian contraction, using zero row sums, gives

    2Ψ'(z) = E ∑_{i<j} (−∂ᵢⱼ H_z)(F)
       · (‖Vᵢ−Vⱼ‖² + dᵢ² + dⱼ² − ‖uᵢ−uⱼ‖²).

All differentiations are under nondegenerate Gaussian smoothing
on compact interior intervals. F and its spatial derivatives are
bounded there and H has at most linear growth. Endpoints follow
by continuity in expectation.

The coefficients are nonnegative. Those incident to i sum to
∂ᵢᵢ H_z ≤ 1/(√z dᵢ), by differentiating the independent jitter
density against a first derivative of H in [0,1]. By (2) only
pairs incident to bad labels can lose, each by at most 4M²
before weighting. Consequently

    Ψ'(z) ≥ −2 M² m (τN/m)²/(√z τh) = −2τMN/√z.

Integration costs at most 4τMN√t. At t, Jensen bounds the term
without jitter by E H(A)=E rank(A), since F is a conditional
mean of the mask. Jitter adds at most √t ∑ dᵢ ≤ 3τW√t.
Therefore Ψ(0) ≤ E rank(A) + 11τW√t.

## 4. Recover decisions from a mean gap

Condition on the signs of Y and use Jensen again. With independent
fair signs per retained ball, bᵢ=√(2t/π) wᵢ, and σᵢ the sign of
the ball containing i (arbitrary outside), we have

    E H(c+σ b) − c·p ≤ s + 11τW√t.

Use [the active-set proof](SCORE_WINDOWS.md#solve-at-one-height)
with intervals [cᵢ−bᵢ,cᵢ+bᵢ). At any height each ball still has
one common sign, so a random prefix includes precisely a fair
independent selection of active fragments along with the forced
labels. The integrated mean active error is at most 12 times
the displayed gap, averaging also over the actual order.

Give **each label** of positive width its own grid of spacing 2bᵢ
and uniform offset. Keep its bit at its unique active grid point.
Different queries can use overlapping fragments. Sorting each
retained ball once answers them all. There are finitely many
possible active and forced sets, so averaging fixes offsets with

    ∑ bᵢ Pr[wrong bit i] ≤ 6(s + 11τW√t).

Since ∑ bᵢ = √(2t/π) W ≥ Ω_τ(N/D^(5/2)), first take τ small
and then c₀ small enough to make this at most δ/8 times total
width. Keep positive-width labels with error at most δ/2. They
carry at least three quarters of the width, hence number at least
3N/8 by W≥MN/2 and wᵢ≤M. This proves the lemma.
