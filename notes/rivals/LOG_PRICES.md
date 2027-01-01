# The sharp cost of pairing across k chains

[Pairing after sorting disjoint lists](RIVAL_ENVELOPE.md) transfers unrestricted transport bounds to perfect matchings avoiding known comparisons, including O(√k) loss on k arbitrary chains.

[Freezing the cover](CORE_RIVALS.md) improves the cost of partial pairing after comparisons to O(√log(2d) · m/(d−m+1)), with √k in place of √log(2d) for k chains of ideals.

For any two bases X,Y of any finite matroid and any k ≥ 1 chains of
sets there is a distribution on **perfect** pairings X − Y to Y − X
with

    E #pairs split by A ≤ 60 √k · (2 rank(A) − |X ∩ A| − |Y ∩ A|)

simultaneously for every supplied set A. The dependence on k is sharp
up to an absolute constant, already on binary matroids with one mask
per chain. No prior order or exchange constraint is imposed.

[Two flags](TWO_FLAGS.md) gives the better constant one for k = 2.
[Partial pairing](PARTIAL_FOREST.md) works with comparison constraints.
This improves the (k+1)√k in [cone prices](CONE_PRICES.md). The trick
is to move **log prices**, so no price can hit zero, and integrate
against a density controlling the whole sum of spatial derivatives.

## Reduce to one price test

Let u_i be k real scores on labels. Write u_i(Z) for their sums on Z
and b_i(Z) = max_basis W u_i(W) − u_i(Z). Put s_i = b_i(X)+b_i(Y).
We prove, for all h satisfying |Δh| ≤ Σ_i |Δu_i| on each pair,

    h(X) − h(Y) ≤ 60 √k Σ_i s_i.                               (1)

For nonnegative mask prices take u_i to be the sum of priced indicators
on chain i. Nesting gives equality of the pair distance Σ_i |Δu_i| with
the total separating price. Greedy fills every member of one chain
simultaneously, so Σ_i s_i is exactly the total priced slack. Metric
assignment duality on the differences and finite minimax now give the
claim, as in [cone prices](CONE_PRICES.md).

## A differential inequality on all of log space

Put p_i = exp(y_i), R = Σ_i p_i^(-2), and

    F(y,t) = max_basis Z [t h(Z) − Σ_i p_i b_i(Z)],
    L = Σ_i (∂ii − ∂i),        L* = Σ_i (∂ii + ∂i).

Here spatial derivatives are in y and t ranges over the real line.
We have F(y,0) ≤ 0. Smooth the maximum by adding small independent
Gaussian noise to the label scores, keeping the subtracted terms
unchanged. For each smoothed function,

    F_tt ≤ R L F.                                               (2)

Indeed ∂ii − ∂i cancels the first derivative from exponentiation,
leaving p_i² times the second directional derivative in score
direction u_i. The Hessian of the smoothed basis support function
is a graph Laplacian by lattice submodularity and translation
equivariance, as in [Gaussian cuts](../cuts/GAUSSIAN_CUT.md).
On every edge (Δh)² ≤ R Σ_i p_i² (Δu_i)² by Cauchy. Sum against
the nonnegative edge weights. Smoothing changes F uniformly by at
most the expected sum of absolute noises.

## A density with a dimension-independent derivative bound

Start with independent p_i of density 30 p²/(1+p)^6 on p > 0.
In log coordinates each density is proportional to
exp(3y)/(1+exp(y))^6. Its log derivative has absolute value at most
3 and its second derivative divided by the density is bounded.
The initial moments E p_i² and E p_i^(-2) are both 6 by integration.

Draw one common time s of exponential rate 12. Independently given s,
add to each initial log price a Gaussian of mean −s and variance 2s.
Write ρ_s for the joint density at fixed s, and ρ for the mixture.
Convolution preserves the coordinate derivative bounds, since they
hold for every translate. The forward heat equation with drift gives
∂s ρ_s = L*ρ_s. Integrate in s to obtain

    |∂i ρ| ≤ 3ρ,      L*ρ = 12(ρ − ρ_0) ≤ 12ρ.

The common time is important. Mixing separately would pay for the
rate once per coordinate. Gaussian moments give

    Eρ p_i² = 6 · 12/(12−2) = 36/5,    Eρ p_i^(-2) = 6 · 12/(12−6) = 12.

## The test function

Set z = 3 |t| √R, g = (1−z)₊² and φ = ρ g/R. Off t = 0 put

    μ = φ_tt − L*(ρ g).

This is an ordinary nonnegative density. To check the sign, work
inside 0 < z < 1 and put a_i = p_i^(-2)/R. Then Σ a_i = 1,
∂i z = −z a_i and ∂ii z = z(2a_i − a_i²). With v_i = ∂i log ρ,

    ∂ii g + (1+2v_i) ∂i g
      = 2z² a_i² − 2(1−z)z(2a_i−a_i²) + (1+2v_i)2(1−z)z a_i
      ≤ [2z² + 12(1−z)z] a_i.

Thus L*(ρ g)/ρ ≤ 12(1−z)² + 2z² + 12(1−z)z ≤ 18,
whereas φ_tt = 18ρ. At z = 1 the first derivatives vanish, so
there is no surface term. At t = 0 the distributional second time
derivative has the additional mass −12ρ/√R.

Multiply (2) by φ and integrate by parts. Passing to the unsmoothed
limit gives

    ∫ F μ ≤ 12 ∫ F(y,0) ρ(y)/√R dy ≤ 0.                       (3)

For detail on tails, first insert smooth cutoffs in y equal to one
on boxes expanding to all space, with bounded first two derivatives.
Time support is then compact. Spatial derivatives through order two
of ρ g are bounded by constants times ρ on |t| ≤ 1/(3√R), for fixed
k. The smoothed F is bounded by a constant times 1 + Σ p_i + |t|
uniformly for noise scales at most one. Since 1/√R ≤ p_1, the second
moments above dominate all integrated terms, including cutoff errors.
Remove cutoffs by dominated convergence, then remove smoothing.
The kink at zero can equivalently be handled by integrating each
half-line separately.

## Read off the cost

On t > 0, the first moments of μ are

    ∫ t μ = Eρ[1/R] = A,       ∫ p_i μ = 6 Eρ[p_i/√R] = B_i.

Indeed the spatial terms vanish by L1 = Lp_i = 0, with the same
cutoff justification. Integrating the ordinary second derivative on
the positive half-line gives φ(y,0) and −φ_t(y,0+) respectively.
By symmetry the negative side has the same moments with |t|.

Test X at positive times and Y at negative times in (3). This gives
A(h(X)−h(Y)) ≤ Σ_i B_i s_i. Jensen gives A ≥ 1/(12k), and Cauchy
gives B_i ≤ 6 √((36/5) A). Hence B_i/A ≤ 60 √k, proving (1).

## From prices to a comparison algorithm

Suppose the k scores are public and the labels have a public partition
into blocks. For some δ > 0, all pairs in different blocks have
Σ_i |Δu_i| ≥ δ, except possibly pairs touching b exceptional labels.
For the true minimum basis G put F₀ = Σ_i b_i(G). Neither G nor F₀
nor the exceptional set need be supplied.

**Prediction.** Using one local matroid optimisation per block with
no cross-block comparisons, we can miss at most

    2b + 480 √k F₀/δ

winners in expectation. The output has the right size. This improves
the linear dependence on k from independently rounding each score
when k grows. In particular it applies to long chains of advice.

Use the [shifted grid construction](../cuts/STOPPED_PRICES.md#from-an-extreme-cut-to-local-answers)
with c = Σ_i u_i and bucket width w = δ/(240 √k). Process buckets
in decreasing c, preserving true order inside buckets. The resulting
direct sum N misses at most F₀/w winners in expectation by the integral
of the rank deficits of the c superlevel sets.

In N take a maximum connectivity cut of whole blocks, of value K.
Start from a c-optimal scan, promoting one side stably for X and
the other side for Y. As in [mask transport](../cuts/MASK_TRANSPORT.md#using-a-few-exceptions-in-the-optimisation-algorithm),
their differences are opposite sides of the cut of size K each.
Each promotion changes at most K winners, matched inside buckets.
Every N basis is an M basis, and the c-optimum is preserved, so the
total score deficit in N for each new basis is at most F₀+wK.
At most b pairs of any assignment can use exceptional labels.
By (1) and assignment duality,

    δ(K−b) ≤ 120 √k (F₀+wK),    K ≤ 2b + 240 √k F₀/δ.

The [local cut predictor](../cuts/LOCAL_CUT.md) in N misses at most
K more winners. Combining costs proves the prediction bound.
All structural choices, including comparisons of public scores, are
free in the weight comparison model. For rational grids one can
round w down within a factor two and adjust the constant.

For bounded block sizes this costs O(n) weight comparisons. By
[single-use repair](../repair/SAMPLE_POTENTIAL.md) and the
[general bound](../general/FUTURE_TREES.md), exact recovery costs

    O(n + (b + √k F₀/δ) L log(2L))

in expectation, L = (1+log* n) log(2+log* n). Thus errors of order
n/(L log(2L)) suffice on the original instance. Alternatively, a
sufficiently small constant fraction suffices with fresh advice
on every minor. Finding suitable scores cheaply remains open.

## Sharpness and scope

Use the [binary evaluation matroid](../cuts/STOPPED_PRICES.md#why-the-square-root-cannot-disappear)
on n = 2^m points for odd m and its two complementary bases.
Each affine hyperplane has combined slack Θ(n/√m). Choose k = Θ(m)
independent uniform hyperplanes with a sufficiently large constant.
Each distinct pair is separated with probability at least half.
A binomial tail bound and union bound over all pairs give a choice
separating every pair at least k/4 times. Every perfect matching
therefore splits at least n/8 pairs on average over the masks.
The required factor is Ω(√k), and the same order holds for any
fixed positive fraction of coverage. Taking m the largest admissible
odd integer below a constant times k gives the bound for all large k.

[LogPrices.lean](../../LinearMatroid/LogPrices.lean) checks weighted
Cauchy and the finite rational algebra of the differential barrier.
The analytic argument and the application of assignment duality
and minimax are written proofs. This result controls which pairs
can be kept close. It does not certify which endpoints win.
