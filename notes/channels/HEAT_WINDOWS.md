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

**Lemma.** For any fixed δ>0, if s ≤ c₀ N/D, we can predict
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
at least N/2 remain. Put

    K = (8/a) log(16m/N),    b = 1/(8K),    M = b+a/64,
    h = MN/(2m).

Use the following radial profile on a ball of centre j, where
r is distance to its centre vector.

    P(r) = M−r/8                  for 0≤r≤a/8,
           b exp(−K(r−a/8))       for a/8≤r≤a/4.

Set w(x)=max(0,P(r)−h) and u(x)=w(x)eⱼ, with distinct orthogonal
unit vectors for the balls. Set both to zero outside. The two pieces
meet at b and P(a/4)=bN/(16m)≤h. Thus the vector field is continuous
across every boundary. Its speed along a unit-speed segment is bounded
both by 1/8 and by K(w+h), since Kb=1/8. Along any segment of length l
from x to y the function log(w+h) therefore changes at speed ≤K.
Integrating the two speed bounds gives

    ‖u(x)−u(y)‖ ≤ min(l/8, (w(x)+h)(exp(Kl)−1)).               (A)

This also covers points in different balls since the segment has
only finitely many pieces. The linear core gives constant height
while the exponential tail gives control relative to the local width.

Write wᵢ=w(vᵢ), uᵢ=u(vᵢ), W=∑ wᵢ. The maximum width M−h≥M/2
is attained by at least N/2 centres, so W≥MN/4 and ∑(wᵢ+h)≤3W.
We will compare the scores cᵢ+√t ⟨uᵢ,Y⟩ to the original mask,
with Y standard normal.

## 2. A short Gaussian interpolation

Write H(x)=max_basis x(B). It is convex and 1-Lipschitz in the
sum norm. As in [Gaussian comparison](../cuts/GAUSSIAN_CUT.md#a-comparison-principle-for-matroid-bases)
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

## 3. Charge deviations at local widths

Write Rᵢ=‖Vᵢ(z)−vᵢ‖. Take t=c₂ τ²/K²≤1/2 with c₂ small enough
for fixed q and 0<τ<1. Uniformly for 0≤z≤t,

    E (exp(4K Rᵢ)−1)² ≤ τ².                                  (2)

Indeed the L² norm of the j-th exponential series term, j≥1,
is at most (4KC√(tj))^j/j! by (1). Using j!≥(j/e)^j this is
at most (τ/2)^j for small c₂. Sum by the triangle inequality.

Set dᵢ=τ(wᵢ+h). Consider a pair where the squared score distance
‖uᵢ−uⱼ‖² exceeds ‖Vᵢ−Vⱼ‖²+dᵢ²+dⱼ². Charge it to the endpoint i
with larger Rᵢ, breaking ties arbitrarily. Its original distance
l=‖vᵢ−vⱼ‖ satisfies l≤4Rᵢ, since otherwise the gradient distance
is at least l/2 while (A) bounds the score distance by l/8.
By the second part of (A), the deficit is at most

    Qᵢ = (wᵢ+h)² (exp(4K Rᵢ)−1)².

This charge needs no simultaneous high-probability event.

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
density against a first derivative of H in [0,1]. For each realisation
all deficits charged to i are bounded by Qᵢ before weighting.
Consequently by (2)

    2Ψ'(z) ≥ −∑ E Qᵢ/(√z dᵢ) ≥ −τ ∑(wᵢ+h)/√z ≥ −3τW/√z.

Integration costs at most 3τW√t. At t, Jensen bounds the term
without jitter by E H(A)=E rank(A), since F is a conditional
mean of the mask. Jitter adds at most √t ∑ dᵢ ≤ 3τW√t.
Therefore Ψ(0) ≤ E rank(A) + 6τW√t.

## 4. Recover decisions from a mean gap

Condition on the signs of Y and use Jensen again. With independent
fair signs per retained ball, bᵢ=√(2t/π) wᵢ, and σᵢ the sign of
the ball containing i (arbitrary outside), we have

    E H(c+σ b) − c·p ≤ s + 6τW√t.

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

    ∑ bᵢ Pr[wrong bit i] ≤ 6(s + 6τW√t).

Since ∑ bᵢ = √(2t/π) W ≥ Ω_τ(N/D), first take τ small
and then c₀ small enough to make this at most δ/8 times total
width. Keep positive-width labels with error at most δ/2. They
carry at least three quarters of the width, hence number at least
3N/8 by W≥(M−h)N/2 and wᵢ≤M−h. This proves the lemma.
