# When is an approximate sample solve good enough?

[Asymmetric covers](FACE_FLOW.md#a-stronger-weighted-hall-test) can pay for imperfect samples even at zero unweighted margin.

[Pricing the contraction](FACE_SURPLUS.md) lets us use arbitrarily small constant sample fractions across a wider density range.

[Random sampling](SAMPLE_SCORE.md) avoids the face sensitivity by using only the approximate counts at sampled labels.

[Random releases](HALF_RELEASE.md) predict from two arbitrary starting
bases, paying only for movement above a quadratic baseline.

A single misplaced unit can destroy almost the entire guarantee of
[face votes](FACE_VOTES.md). There is a different error measure under
which the loss is at most one prediction error per bad label. It is
cheap to estimate without solving the sample, and the estimate itself
produces the prediction.

## Width pays for mistakes

Let n = 2r and let the ground set partition into two bases. Take
**any** feasible sum c of two basis indicators. Let f count the
zeros, equivalently the twos. Draw an arrow x → y when y is cheaper
and moving one unit from x to y preserves feasibility. As before,
use public tie breaks. The arrows are transitive because every tight
set containing y must contain x, and this condition together with
the price order characterises the arrows.

For any antichain A (no arrows internally) we can predict the entire
minimum basis G by a set Q with

    |Q △ G| ≤ r + f − |A|.                                      (1)

The labels in A need not be sampled. For instance, we can start with
all counts one, inspect the whole ground set and pay no sample cost.
In that case the width alone gives a lower bound on our advantage
over guessing. For a single large uniform matroid this width is one.

Here is the proof. Use the matroid K of bases saturating every tight
set of c, with rank k. From [the certificate](FACE_VOTES.md#a-prediction-certificate)
we have 2k(X) ≥ c(X) everywhere and |Q △ G| ≤ r + |Q| − 2k(Q)
on sets closed under the arrows.

Take P to be all successors of A. This is disjoint from A and
P joined with any subset of A is closed by transitivity. Define

    I = {x ∈ A : k(P+x) > k(P)},   Q = P ∪ I,   L = P ∪ (A−I).

Distinct members of A must be separated by some tight cut, since
otherwise they are comparable. K splits across each such cut.
Therefore adding the members of A over P has independent rank
increments, giving k(Q) = k(L) + |I| and the exact identity

    2k(Q) − |Q| = |A| + 2k(L) − |L|.

The last two terms together are at least c(L) − |L| ≥ −f.
This proves (1). The identity also gives a version on **any** supplied
face, in any rank, by charging the actual deficit |L| − 2k(L).

## How to use an imperfect solver

Suppose c is one outside a sample S of size s, with w ones inside.
Let d be the fewest sampled labels whose removal destroys all internal
arrows. Equivalently, fix those labels at their **current counts** so
that c is optimal on the remaining free labels. This equivalence follows
by the single-exchange test on the two-copy minor. It permits a solver
that was exact for a price order changed on d labels.

Since 2f = s−w, taking a largest antichain in S gives

    |Q △ G| ≤ (n−s−w)/2 + d.                                   (2)

We can attain (2) with (1+ε)d in place of d in expectation and
expected O_ε(n) additional comparisons for fixed ε > 0.

Make a left and a right copy of each sampled label, with an edge
from the left donor to the right recipient for each internal arrow.
The minimum bipartite vertex cover size is exactly d.

* Removing every label named by a cover leaves an antichain.
* A matching of size h stitches into s−h disjoint directed paths
  including singletons, since prices decrease strictly. An antichain
  meets each path at most once by transitivity. Thus d ≥ h.
  Apply bipartite matching duality.

Use [near-minimum cover](../certificates/PIVOT_DESCENT.md) on the
public feasible transfers, comparing original labels when asked
about copies. Keep the labels unnamed by the returned cover.
Find P by [batched maxima](../../THEORY.md#verification-and-sampling)
over potential donors in A for each recipient. The remaining rank
calculations are free. The returned bound using the actual antichain
holds on every run. There is no need to know d in advance.

In particular the [sample target](FACE_VOTES.md#comparison-budget-and-open-step)
becomes E[s+w−2(1+ε)d] ≥ 0.653n. A universal linear-cost construction
meeting it remains open.

## One unit can destroy the face

Use m ≥ 2 levels, two labels per level, with prefix quotas i on
the first i levels Eᵢ. Prices increase in the order

    a₁, b₁, a₂, b₂, …, aₘ, bₘ.

Greedy takes every a. Release all the a's, freezing one copy of
each b. The exact counts are all one since each sample prefix can
take at most its length by the doubled quota, attained simultaneously.
The exact face gives zero errors.

Instead move one unit from a₁ to aₘ. This is feasible. One colour
takes all b's except that it substitutes aₘ for bₘ. The other takes
a₂ through aₘ and bₘ. Both are bases. The new vector differs from
the optimum at just two labels.

The only tight sets now are ∅, {aₘ}, E−{a₁}, E. Indeed the rank of X
is minᵢ (i + |X−Eᵢ|), including i = 0. This follows by scanning levels,
updating the number kept to the smaller of the new quota and the old
count plus the arrivals. For each i the doubled bound minus c(X) is

    (2i − c(Eᵢ)) + c(Eᵢ−X) + Σ over x in X−Eᵢ of (2−c(x)).

The first term is one at every interior level. The endpoints give
exactly the four stated sets.

Consequently the first 2m−1 labels form a chain of arrows from dearer
to cheaper. Every closed prediction takes a prefix of that chain,
with at most one more winner than loser. Adding bₘ cannot help.
So the **best possible closed prediction makes m−1 errors**, attained
by taking just a₁. The sample itself is a chain with d = m−1.

This is a limitation of using that face. Repairing the misplaced unit
or exploiting the original quotas is still possible. In particular
it gives no lower bound for general comparison algorithms.

## Checks

[Lean](../../LinearMatroid/FaceWidth.lean) proves the cover-to-antichain
step, closure, the rank sum over arbitrary duplicate-free sublists
under the separation hypotheses, and the score identity and bound from
the size and rank relations. Matching duality, the complexity argument
and the staircase construction above are written proofs.

[Exhaustive check](../../scripts/check_face_width.py) covers all 25,305
feasible count vectors across the 405 labelled six-element binary
rank-three matroids admitting two disjoint bases, with 663,930
antichains. It separately checks the tight sets and best closed
prediction for two through nine staircase levels.
