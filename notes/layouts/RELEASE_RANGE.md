# How much can a prefix count move under arbitrary releases?

[Local core accounting](../batches/LOCAL_CORE_BILL.md) reduces the cubed double
logarithm in the uneven bound to b(x) L(x), where b is the double
logarithm and L is the general optimisation rate at size x.

[Release area](RELEASE_AREA.md) compares separate gap maxima with
the largest total deficit attained by any single release.

The distance in [seam repair](SEAM_REPAIR.md) need not survive even
the first random minor. We give an exact replacement statistic and
a sufficient condition for linear comparisons using its distribution.
All statements concern one fixed price order with public tie breaks.

## A linear area can become quadratic

Take q disjoint parallel triples, each of rank one, in layout

    b₁,a₁, b₂,a₂, …, b_q,a_q, y₁,…,y_q.

Within triple i let aᵢ be cheapest, then yᵢ, then bᵢ. The layout
basis B takes the b's, the optimum takes the a's, and the entire
deficit area is q with maximum depth one.

Independently release each label with probability p, contracting
unreleased members of B and deleting unreleased outsiders. This is
the first corner of [square repair](../repair/SQUARE_REPAIR.md). In each
triple with bᵢ and yᵢ released but aᵢ absent, the free layout still
takes bᵢ while the free optimum takes yᵢ. For i ≤ q/2 the interval
between them contains at least q−1 labels of other triples. Each
of those survives independently at rate p. The expected area even
in **compressed free positions** is therefore at least

    floor(q/2) p²(1−p) (1 + p(q−1)).

Here area is the sum of distances moved inside the independent
triples. This is quadratic for any fixed 0 < p < 1. The example
concerns the parameter, not the cost of solving parallel classes.

## Exact release range

Fix any basis B and any layout, not necessarily related. For a
release set S, let G(S) be the optimum with labels outside S
forced to agree with B, **including** the contracted labels in
the answer. Write

    w(U) = max_S |G(S) ∩ U| − min_S |G(S) ∩ U|.

**Theorem.** The maximum is attained at S = B △ U, the minimum
at its complement. Their difference is exactly the
[cut load](../cuts/CUT_LOAD.md) s(U). Thus w(U) is also half the
[variation of prefix connectivity](../cuts/LOAD_VARIATION.md).

To maximise the count, first release all externally forced winners
and delete all external outsiders. Every formerly free internal
winner stays a winner because its greedy predecessors only shrink.
Internal forced labels have not changed. Next contract all internal
rows and restore all internal outsiders. The external winners can
only disappear, since their predecessors only grow. Total rank stays
fixed. These two changes give exactly B △ U as free set. Apply the
same argument to the complement to minimise the count.

At the maximum the gain over |B ∩ U| is the number of winning
internal outsiders against external rows. At the minimum the loss
is the number of winning external outsiders against internal rows.
These are precisely the two list lengths in the cut load formula.

In particular w is symmetric, and for A ⊆ D,

    w(D−A) ≤ w(A) + w(D)

by taking the range of a difference. Restricting to a smaller
family of releases cannot increase a range. For example first
fixing some labels to B and then releasing any subset of the
remainder gives ranges no larger on the corresponding cuts,
since the fixed contribution is constant. Changing the reference
or forcing labels *against* B has no such justification.

If B is the layout basis and Aᵢ is the first i labels, B already
maximises the count on Aᵢ. Hence w(Aᵢ) is exactly the largest
lifted deficit at i over all releases. In the compressed minor the
free layout basis is B ∩ S, since greedy decisions persist when
correct layout winners are contracted and correct losers deleted.
The same w(Aᵢ) bounds its deficit at the corresponding gap.
In the triple example the range just after all the pairs is q,
despite zero deficit there at full release.

## A bound on the distribution, with no supplied ranges

For any reference B and layout write wᵢ = w(Aᵢ) and
b(t) = 1 + log₂ log₂(2+t). Exact minimum basis optimisation costs
expected

    O(n + Σᵢ b(wᵢ)³)

comparisons. The algorithm need not know any of the wᵢ. Only
comparisons are charged. In particular it suffices that the average
of the cubed double logarithms is bounded. For example a power tail
#{i : wᵢ ≥ t} ≤ Cn/t^α for any fixed α > 0 and t ≥ 1 suffices,
by summing over dyadic t. No linear bound on Σ wᵢ is required.
As usual charge separately for obtaining B and the layout.

**Hierarchy.** Use spacings mⱼ = 2^(2^(2^j)) for j = 0,1,…
up to but excluding the first spacing at least n. Partition the
layout into intervals at each spacing with one common random
offset, uniform modulo the largest used spacing. The spacings
divide one another. Add a single root and singleton leaves.
If there are no intermediate levels the size is bounded.

**Comparison bill.** Use [cut load](../cuts/CUT_LOAD.md#algorithm) on
this tree. We spell out the change for unbounded branching.
The two batches for all external lists cost

    O(n + Σ_U w(U) b(w(U))³)

by [uneven batch correction](../batches/BATCH_CORRECTION.md#a-second-bound-for-uneven-error-counts).
At a parent V contract all child winners and delete all child
losers certified by the two extremal releases. Each child's
certificates hold for every larger release containing that child,
including the parent's pruned endpoint problems. The children
partition V. Each endpoint solve therefore uses at most

    w(V) + Σ_{U child of V} w(U)

free labels, at most 2|V|. Use the [general double-log solver](../general/CHANNEL_RAMPS.md)
with fresh coins at rate O(b(|V|)) per free label. This also
suffices at the root for the answer itself. Singletons take
constant cost each. A level-j node U pays for its appearances
both at itself and at its parent, whose size is at most mⱼ₊₁.
Since b(mⱼ₊₁) = O(2^j), all bills together are at most

    O(n + Σⱼ 8^j Σ_{U at level j} w(U)).

**One gap at a time.** A level-j interval bounded by gaps l,r
has range at most min(mⱼ,w_l) + min(mⱼ,w_r), by the range
inequality and the number of labels in the interval. Both end
gaps of the whole layout have zero range. An internal gap is a
boundary with probability 1/mⱼ and touches at most two intervals.
Thus a gap of range w pays in expectation at most a constant times

    Σⱼ 8^j min(1,w/mⱼ) = O(b(w)³).

Indeed let J be the first index with m_J > w. Through J the
geometric sum is O(8^J), which is O(b(w)³) using m_(J−1) ≤ w
when J > 0. Thereafter consecutive charges halve or better since
mⱼ₊₁ ≥ 16 mⱼ for j ≥ 1. The first ratio if J = 0 only changes
the constant. Summing proves the theorem.

The two ingredients matter separately. A binary tree can visit
each gap at too many scales. Jumping too far makes a small child
pay its parent's high per-label comparison rate.

[Lean](../../LinearMatroid/ReleaseRange.lean) proves the maximising release
using the rank identities of an independent, spanning reference,
the interval inequality and geometric accounting lemmas. The
hierarchy algorithm and its expected bound are written proofs.
The [test](../../scripts/check_release_range.py) compares the two extremal
releases with every release on every cut of small binary and
Vámos instances.
