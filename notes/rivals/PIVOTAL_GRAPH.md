# When independent sampling fails, look for frequent threshold partners

[Partial groups](PARTIAL_LEAKAGE.md) let us predict on just the small groups with few external threshold partners. The error exponent 1/d for group size d is sharp when the remaining labels are unrestricted.

[Competition under random contractions](RIVALS.md) recovers the
bins of a nested quota system and their order up to reversal.
Relative partner scores suffice even when absolute scores are small.

[Bounded groups](GROUP_LEAKAGE.md) with little external partner
probability under a uniform permutation have small connectivity
across every union of groups. This gives an exact expected linear
comparison algorithm when the external mass is sufficiently small,
with no restriction on the real input order.

[Calibrated random priorities](CALIBRATED.md) reproduce any given
basis marginals. A bounded potential pays for changes in the graph
of threshold partners even when every priority offset is recalculated
after observing comparisons.

[Across a recursion tree](PIVOTAL_TREE.md), even pairs which become
frequent and fade before their endpoints separate cost linear total
comparisons at any fixed threshold.

[One round of actual comparisons](PIVOTAL_WINDOW.md) buys a linear
change in the best compatible synthetic cost in the large-loss case.

Pick a fractional basis p (a mixture of basis indicators). In the
two-complementary-bases problem we can take p constant at 1/2.
Draw independent uniform Uᵢ on [0,1]. Run cheapest-first greedy on
the artificial priorities

    Sᵢ = Uᵢ − pᵢ.

The shift puts the independent sample R = {i : Uᵢ ≤ pᵢ} exactly at
the zero cutoff. None of this queries the real weights.

For each i, run the other labels in priority order until they span i.
Call the priority at that instant the threshold, using −∞ for a loop
and +∞ for a coloop. Clip it to Iᵢ = [−pᵢ,1−pᵢ] to obtain Tᵢ. Put

    qᵢⱼ = Pr[Tᵢ = Sⱼ],    j ≠ i,       qᵢᵢ = 0.

This is a graph of **actual threshold partners** in synthetic greedy
runs. An edge means that moving i past j sometimes changes the answer.

**Dichotomy.** For every ε > 0 there are constants c, τ > 0 such that
if D = r(E) − E r(R) ≥ εn, there is a matching of at least cn edges
with qᵢⱼ ≥ τ. The graph depends only on M and p. This strengthens the
interpretation of the pairs in the [slack argument](SLACK_GRAPH.md),
which gave a cut bound without asking for frequent pivotality. The
two graphs need not be the same.

**Price of a split.** For any A, let N be the direct sum of the
restriction to A and the contraction of A. Write C(M,p) for the
expected minimum synthetic cost. Even for arbitrary shifts p in
[0,1]ⁿ we have

    ∑_{i,j separated by A} qᵢⱼ³ ≤ 12 (C(N,p) − C(M,p)).       (1)

Count both orientations. Equality holds for splitting one parallel
pair with equal shifts. In any binary tree of ordered splits with
inherited shifts, recompute q in each node. At most 12n/τ³ undirected
edges of weight at least τ are cut in total, since the costs telescope
and lie between −n and n. A label may participate many times.

## Why the graph is symmetric

At time t let Fᵢ(t) be the probability that the other labels with
S ≤ t span i. Each j enters independently with probability
zⱼ(t) = clamp(t+pⱼ,0,1). Let dⱼ(t) be the difference between the
conditional span probabilities forcing j present and absent, with i
implicit. Then

    qᵢⱼ = ∫_{Iᵢ ∩ Iⱼ} dⱼ(t) dt.

Condition on Sⱼ. The pivotal event means i and j are nonloop
parallel elements after contracting the earlier labels other than
i,j. This is symmetric. Each row sums to at most one, by uniqueness
of the threshold partner. All integrals are piecewise polynomial
with rational data for rational p.

## A cut separates a threshold from its input

Couple M and N using the same priorities. The new threshold T'ᵢ
depends only on the other priorities in i's block. It increases
weakly for i in A and decreases weakly for i outside A, by the
span tests for restriction and contraction.

For j across the cut, condition on all priorities except Sⱼ.
On the event Tᵢ = Sⱼ the distance from Sⱼ to T'ᵢ is one-sided.
The unconditional mass of this event within distance s is at most s,
since a unit-density variable must fall in a specified interval
of length s. Hence the event contributes at least

    ∫₀^q 2s(q−s) ds = q³/3

to E(Tᵢ−T'ᵢ)², with q = qᵢⱼ. Equivalently the cheapest placement of
mass q is the adjacent interval [0,q] in distance coordinates.
These events are disjoint within a row up to null sets.

Let B,H be the synthetic optima on M,N. Match B−H to H−B by
[feasible replacements at B](PROBE_STABILITY.md#1-paying-for-changed-winners).
For x matched to y, Sᵧ−Sₓ bounds both Tₓ−Sₓ and Sᵧ−Tᵧ, by the
available swap. Clipping only reduces the margins. Summing over
changed labels therefore costs at most twice the realised gap.
Condition on all priorities except Sᵢ. Its expected margin on
disagreement is exactly (Tᵢ−T'ᵢ)²/2 by integration between the two
thresholds. Summing proves (1).

## Light rows have concentrated thresholds

Here is the analytic step. Uniformly over all rows with
maxⱼ qᵢⱼ ≤ η, we have E|Tᵢ−E Tᵢ| → 0 as η → 0. It suffices to bound
∫_{Iᵢ} Fᵢ(1−Fᵢ), half the expected distance between independent copies.

Off the finitely many breakpoints, differentiating the multilinear
span probability gives F'ᵢ = ∑_{j active} dⱼ, with active meaning
0 < zⱼ < 1. Encode each uniform variable by independent fair bits.
At t the influence of digit ℓ of j is at most

    dⱼ(t) min(2^(1−ℓ), 2zⱼ(t), 2(1−zⱼ(t))).

Indeed a flip must toggle the threshold test for j and j must be
pivotal. The two sides of the toggle have equal mass. Total bit
influence is at most 2F'ᵢ. Whenever all bit influences are at most
a < 1/4, the [KKL edge-isoperimetric theorem, Chapter 9.6](https://arxiv.org/pdf/2105.10386)
gives Fᵢ(1−Fᵢ) ≤ O(F'ᵢ/log(1/a)). One can first round all rates
down to dyadic rationals. For fixed n, the finite-dimensional
pivotal probabilities converge, the geometric tail bounds are uniform,
and one can use 2a in the finite-bit bound before taking the limit.

For the exceptional times, take h = 3η/a < a/4 with η positive.
Ignore the last h of Iᵢ. A digit with influence above a implies
dⱼ(t) > a and both mixing probabilities exceed a/2. Thus j stays
active through t+h. Somewhere in this interval dⱼ must fall to
at most a/2, or its integral would exceed η. Write f,g for the span
probabilities forcing j absent and present. Both increase weakly.
For g−f to fall by a/2, f must rise by at least a/2. Even keeping the
old mixing probabilities this raises Fᵢ by at least a²/4. Increasing
the mixing rate can only help. Since ∫(Fᵢ(t+h)−Fᵢ(t)) dt ≤ h over
the real line, the exceptional length is at most h+4h/a².
First send η to zero at fixed a, then send a to zero.

## Why the shifts work

Concentration around the wrong thresholds would be useless.
Write H for synthetic greedy on M, aᵢ = Pr[i ∈ H] and
λᵢ = E Tᵢ = aᵢ−pᵢ. Put L = ∑ E|Tᵢ−λᵢ|. We claim

    ∑ λᵢ² ≤ √(4nL),       2D ≤ E|H △ R| ≤ L + ∑ |λᵢ|.        (2)

The second bound couples the two tests Sᵢ < Tᵢ and Sᵢ < 0.
For the first, fix any basis G. Given H choose a matching from H−G
to G−H by feasible exchanges, depending only on the two sets.
Condition on H and the priorities of all its losers. The winners
now have independent uniform priorities on [−pₓ,Tₓ]. Indeed the
event that H is optimal is precisely the conjunction of the feasible
single-swap inequalities. Thus each winner has a fixed upper limit
given by its cheapest replacement, clipped to its own range.

For a matched x,y we have Sₓ ≤ Tᵧ, since x can be removed for y
and y lost. For u = λₓ ≥ v = λᵧ, t = Tₓ, the conditional expectation
z of (Sₓ−v)₊ is at least (t−v)₊²/4. Indeed Sₓ stochastically
dominates a uniform variable on [t−1,t]. For d = t−v in [0,1]
the latter gives d²/2. For d in [1,2] it gives d−1/2 ≥ d²/4.
The second case matters when v lies below the winner's entire range.
Since u,v,t lie in [−1,1],

    (u−v)₊² ≤ 4z + 4(u−t)₊.

Also z is bounded by the conditional expectation of |Tᵧ−λᵧ|.
Summing and removing the conditioning bounds the expected sum of
squared positive differences by 4L, since the endpoints are disjoint.
Cauchy bounds E[λ(H)−λ(G)] by √(4nL). Average G independently from
a mixture with marginals p. The left side becomes λ·(a−p) = ∑ λᵢ².

Consequently if D ≥ εn then L ≥ c₀n for some c₀(ε)>0. A positive
fraction of rows must have a partner of weight at least τ(ε), by
the concentration bound and the unit range. The threshold graph has
degree at most 1/τ. A maximal matching gives the claimed result.

## Consequence for adversarial orders

Use p equal to the winner marginals of a [hard prior](HARD_SPLITS.md).
We can require that E[C(N,p)−C(M,p)] = o(n) for every cheap ordered
split with o(n) expected answer error, on a single hard sequence.
Here p is frozen when testing the split. To account for posterior
changes in the recursive proof, include the bounded statistic

    (−C(M,p) − ∑ pᵢ² + 2n)/(3n)

in the ordered-slice record construction of [repeated tests](PROBE_STABILITY.md).
It is concave in p. In fact the gradient of −C is a, by uniqueness
almost surely. Its off-diagonal derivatives are −qᵢⱼ by differentiating
the integral of 1−Fᵢ over Iᵢ. Its diagonal derivatives equal the row
sums of q by invariance under a common shift. These formulas hold
also by continuity at coincident endpoints, extending shifts to real
numbers. The Hessian quadratic form is ∑_{i<j} qᵢⱼ(vᵢ−vⱼ)² ≤ 2∑ vᵢ².
Subtracting the square sum gives concavity. The numerator is also
3-Lipschitz in the ℓ₁ norm.

Thus on each transcript replacing the child marginals by their
conditional means can only increase the averaged statistic. Replacing
those means by the original p costs o(n) in the unnormalised sum by
the posterior movement bound and the answer error. At frozen p the
drop is exactly the cost gap, up to the factor three. In the record
argument the posterior movement bound itself follows first from
concavity at the *parent* applied to the conditional child answers
lifted to the full ground set, since the frozen gap is nonnegative.
This avoids assuming posterior stability before establishing it.

In particular, if independent rounding loses linearly, there are
linearly many **fixed disjoint frequent partners** whose mean
distance in the true order is o(n). Split at a uniformly random
prefix length, found by linear selection, and apply (1). Each pair
is cut with probability equal to its distance divided by n.

The remaining gap is substantial. The synthetic exchange context
need not occur in the real order. Even two parallel pairs in direct
sum can be arranged so that one label from each pair comes first,
far from its partner. That order is easy precisely because it cuts
the heavy edges. The hard case keeps them together. We still need
to turn proximity and pivotality into progress on the real answer,
or exploit the small-D case at all scales.

## Checks

[Lean](../../LinearMatroid/PivotalGraph.lean) checks the local moment
comparison, summation of the split price given the row and matching
bounds, the conditional probability jump and the exchange inequality.
The probability, KKL, matching and hard-prior arguments are written
proofs. [Exact tests](../../scripts/check_pivotal_graph.py) integrate the rank and
pivotal polynomials on every ordered binary split of 24 small binary
examples with varying shifts, Vámos and the sharp parallel pair.
