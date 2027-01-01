# Freeze a vertex cover to one answer

[Permanent splits](IDEAL_SPLIT.md) give perfect opposite-shore pairings using only unknown comparisons with O(log³(2d)) loss on all ideals of any matroid.

Let U,V be two orders extending the comparisons P, with greedy bases
B,C. Write X = B − C, Y = C − B, d = |X| = |Y| > 0. Give any family
of P-ideals nonnegative prices. Set

    c(x) = total price of sets containing x,
    D(x,y) = total price of sets separating x,y,
    f(H) = Σ_A price(A) [rank(A) − |H ∩ A|],    S = f(B)+f(C).

For t > 0 let b be the maximum number of disjoint P-incomparable
X,Y pairs at distance strictly below t. Then

    t(d−b) ≤ 48 L S,                                           (1)

where L = O(√log(2d)) for arbitrary ideals, and we can also use
L = 60√k if the sets lie in k chains. This improves the dependence
on the number of unpaired labels in [ideal rivals](IDEAL_RIVALS.md).

In particular for 1 ≤ m ≤ d, **one distribution** on m disjoint
unknown X,Y comparisons satisfies, simultaneously on the supplied
ideals A,

    E #pairs split by A ≤ 48 L m/(d−m+1) · (2r(A) − |B ∩ A| − |C ∩ A|).

Indeed take t just above 48 L S/(d−m+1). Trim to m pairs. By
finiteness the limiting cost bound is attained, even if S = 0.
Apply finite minimax to the split counts minus the advertised bounds.
For m about d/2 the √k dependence is sharp by the binary example
in [log prices](LOG_PRICES.md) with empty P. At m = d the dependence
on d is still expensive. A P-incomparable pair need not distinguish
the two orders unless P contains all their common comparisons.

## An algorithm after a transcript

For a **single** pricing of ideals choose a compatible basis H
minimising f by free search. For an unknown true answer G we have

    |G − H| ≤ b(H,G) + 96 L f(G)/t.                            (2)

Only the matching number of close unknown pairs between the two
differences matters. One may use any upper bound, such as the number
of labels meeting all close unknown pairs, or the sum of a fractional
vertex cover. The exceptional labels need not be known. For a bound
independent of d take L for size n. One can restrict compatibility
to any known promise containing the true order.

For example, given public scores from k chains and some earlier
comparisons, compare a chosen sparse set of pairs and take transitive
closure. If all but b labels now have no close unknown pair among
themselves, (2) applies. It even suffices that for **each** rival of
H a different exceptional set of size b exists on its disagreement
graph. The public sets must still be ideals, which persists under
additional comparisons. A supplied chain of ideals need not have
any of its internal boundaries established by comparisons.

By [prediction repair](../repair/SAMPLE_POTENTIAL.md) with the
[general solver](../general/FUTURE_TREES.md) this costs, beyond
preparation, expected

    O(n + (b + L f(G)/t) J log(2J)),    J = (1+log* n) log(2+log* n).

For expected linear cost it suffices to make the parenthesis
O(n/(J log(2J))) in expectation. With fresh linear preparation on
every minor a sufficiently small constant fraction also suffices.
Constructing that preparation in general remains open.

## The proof

We need just one black box on matroids with **no order restriction**.
If the two basis differences have size K each and every pair across
them has distance at least r, then

    r K ≤ L (sum of their two deficits).

Use the [universal threshold bound](UNIVERSAL_PAIRS.md#a-matching-at-a-given-distance)
after normalising prices, or the [log price assignment](LOG_PRICES.md)
for chains. Take L ≥ 1 uniform for minors of size at most 2d.
All masks below trace to the surviving labels, retaining prices and
chain structure. They need not remain ideals for the black box.

### 1. Bucket by total score

Contract common winners and delete common losers. This preserves
both answers on the differences and can only lower the two deficits.
Reuse U,V for the restricted scans. By bipartite vertex cover duality
choose b labels Z covering all short unknown X,Y pairs.

Set r = t/4 and w = t/(16L). Use a uniformly shifted width-w grid
on c. In each scan process buckets by decreasing score, preserving
its internal order. Equivalently scan the direct sum N of bucket
minors obtained by contracting preceding buckets. Choose a shift
with total misses e across both scans at most S/w. To see this,
stably promote the cumulative bucket prefixes largest first. Each
promotion costs its current rank deficit and earlier promotions can
only increase the winner count in a nested smaller prefix. Integrate
the original deficits over score thresholds. The integral is the
gap to the maximum c basis score, bounded by the original priced
deficit. The shifted grid has density 1/w.

Call the new bases B',C'. Each has c score at least its own original
score. Indeed promoting a prefix keeps its previous winners and gains
only at the expense of later labels. Ranks in N are at most original
ranks by diminishing returns across buckets. Thus f_N(B') ≤ S.

### 2. Keep just the uncovered differences

Let d' = |B' − C'|. Contract common winners of B',C' and delete common
losers in N, leaving two complementary bases. Let u count the surviving
labels whose new shore is opposite their original one. Then

    d' − u = d − e.

Each of the 2(d−d') removed labels changed one membership bit and
each reversed label changed two, accounting for all 2e changes.

**Fix all u reversed labels and the surviving members of Z to B'.**
Contract those in B' and delete the others. Call the resulting minor
Q. It is still a direct sum over buckets. U gives exactly the remaining
X labels, since promoting greedy winners and removing losers preserves
the other decisions. V still takes at least

    d' − b − u = d − e − b

Y labels. Deleting a winner preserves the other winners, and moving
an independent contracted set first loses at most its size in other
winners. This is why the cover costs only once.

### 3. A cut now measures all remaining disagreements

Within each bucket connect remaining labels at distance below r.
Every opposite-shore pair in a component is comparable. Indeed an
opposite-shore distance below 4r forces comparability by the cover,
and then equals the absolute c difference by the ideal property,
hence is below w. The triangle inequality propagates this gap along
paths as in [the core lemma](IDEAL_RIVALS.md#buckets-and-the-uncovered-labels)
and [its Lean proof](../../LinearMatroid/IdealRivals.lean).

Let K be maximum connectivity in Q over unions of these components.
Apply the [local cut predictor](../cuts/LOCAL_CUT.md) to both orders.
Each prediction misses at most K winners, and both predictions have
the same Y count. Indeed the predictor uses fixed block minors in
one public orientation. Within each block all cross-shore comparisons
agree, so the orders differ only by adjacent same-shore swaps. Such
a swap preserves the count on each shore in greedy, including in
reverse order in the dual. For padding, assign fixed counts to blocks
up to capacity and add the first prescribed number of local rejections.
This is greedy in the union with a uniform matroid, whose rank on T
is min(|T|, localRank(T) + padding). Complementing in the dual also
preserves count agreement. Since U takes no Y labels, V takes at most
2K. Thus

    d ≤ b + e + 2K.

### 4. Bound the cut in the minor

The U basis of Q extends to B' by adding the contracted labels.
Consequently its deficit in Q is at most f_N(B'), by the rank
inequality for contraction on each mask. A maximum c basis of Q
has no larger deficit. Start from a greedy order for this maximum
and promote a maximising cut stably, then independently promote
its complement from the same order. The two extreme bases differ
in K places across the cut. Each differs from the starting basis
in at most K places. All changes balance within buckets, so each
loses at most wK in c score.

Apply the black box separately in each bucket. The two differences
there are in distinct components across the cut, hence separated
by at least r. Connectivity adds over buckets and the sum of the
bucket deficits is exactly the deficit in Q. Thus

    (t/4) K ≤ L (2S + 2wK),     K ≤ 16 L S/t.

With e ≤ 16 L S/t this proves (1). The key is that the c-optimum
of Q is affordable because one original answer survives on it.
There is no need to attach the deleted cover to the components.

[CoreRivals.lean](../../LinearMatroid/CoreRivals.lean) proves the
rank-scan retention bound, the discarded-label identity and the
residual and threshold arithmetic. The assembly, transport input
and minimax are written arguments.
