# Pair opposite shores while avoiding every known comparison

[Permanent splits](IDEAL_SPLIT.md) give perfect opposite-shore pairings using only unknown comparisons with O(log³(2d)) loss on all ideals of any matroid.

[Freezing the cover](CORE_RIVALS.md) improves the cost of partial pairing after comparisons to O(√log(2d) · m/(d−m+1)), with √k in place of √log(2d) for k chains of ideals.

[Partial pairing](PARTIAL_FOREST.md) keeps only unknown comparisons and covers half the disagreements at constant loss for a fixed number of laminar families, even for masks that violate the known order.

[Signature hierarchies](SIGNATURE_JOIN.md) give perfect pairings with constant loss for boundedly many partitions into ideals.

[Exchange matchings on forests](FOREST_RIVALS.md) give perfect coverage under a laminar restriction. Two chains can force a square-root loss when all pairs must be exchanges.

[Chains of ideals](CHAIN_RIVALS.md) admit perfect matchings with factor one, even with all exchanges at a prescribed one of the two bases in the distribution version.

Let P be the order information already learned, cheaper first.
Take two linear extensions U,V with greedy bases B,C in any matroid.
Write X = B − C, Y = C − B, d = |X| = |Y| > 0. For an ideal A of P
(a possible prefix) put

    s(A) = 2r(A) − |B ∩ A| − |C ∩ A|.

**Theorem.** Fix 1 ≤ m ≤ d and put q = d−m+1. There is one law on
matchings of m pairs from X to Y such that every pair is incomparable
in P and simultaneously for every ideal A,

    E # pairs split by A ≤ O(√ln(2d) · md/q²) s(A).             (1)

Take P to contain exactly the comparisons shared by U,V and every
pair reverses between the orders. We do not prescribe which endpoint
comes first in U. For a smaller P the conclusion is incomparability
in that P, with the bound applying to its larger family of ideals.

For any fixed fraction strictly between zero and one the loss is
Θ(√log d) in the worst case, already with no known comparisons by
the [binary lower bound](UNIVERSAL_PAIRS.md#sharpness). Unlike the
[representation argument](../cuts/IDEAL_MATCHING.md) this works over
every matroid and prescribes opposite shores. The price deteriorates
near full coverage. With empty P the [perfect pairing](FULL_PAIRS.md)
has much better dependence on q.

## What this gives a comparison algorithm

Take two possible answers far apart after a transcript. With just
unweighted computation one can draw a batch of disjoint still-unknown
comparisons between their disagreements. For any compatible true
order the expected sum of the pairs' positional distances is at most
the factor in (1) times the sum of s over its prefixes. This follows
by adding (1) over the prefixes. Neither candidate need be correct.
We have no universal bound on the resulting membership information.

## Reduce to a short-edge matching

Contract common winners and delete common losers. Both greedy scans
are preserved on the remaining labels, since common winners are
independent in each scan and moving them first retains the same basis.
Each mask traces to an ideal and its slack can only decrease. Work
now on complementary bases X,Y. Fix any probability law on ideals A.
Write

    D(i,j) = Pr[A splits i,j],    c(i) = Pr[i ∈ A],
    f(Z) = E[r(A) − |Z ∩ A|],    S = f(X)+f(Y).

D is a pseudometric. Comparable labels satisfy D(i,j)=|c(i)−c(j)|.
For a threshold t > 0 form the bipartite graph of incomparable
opposite-shore pairs with D < t. Let Z be a minimum vertex cover
and b its size. By König's theorem b is the maximum matching size.

Let L ≥ 1 be the O(√ln(2d)) constant in the
[threshold inequality](UNIVERSAL_PAIRS.md#a-matching-at-a-given-distance).
For any two bases and any mask law, if at most e disjoint pairs
between their differences have D < h then

    h (number of differences on one shore − e)
      ≤ L (sum of expected slacks of the two bases).           (2)

This holds for h > 1 too since then all pairs are short. We will
use (2) on minors with **no order restriction**.

Put J = ceil(16d/q), r = t/4, h = r/(4J), w = h/(4L).
We prove

    d ≤ b + 8d/J + 12 LS/h.                                   (3)

Thus if 48 LS/h ≤ q, then b ≥ m. Take t = 768 J LS/q when S > 0,
or arbitrarily small t when S = 0. A matching of m short edges
costs at most mt. Finite minimax as in [universal pairs](UNIVERSAL_PAIRS.md#one-law-for-all-cuts)
gives (1), since J ≤ 17d/q. The game has only incomparable matchings
as rows. Its law needs no prices or information about the true order.

## Buckets and the uncovered labels

Bucket the labels by c with width w and a uniform random shift.
Process buckets in decreasing order, preserving the respective scan
inside each bucket. This means working in the direct sum N of the
bucket minors obtained by contracting earlier buckets.

For both scans together the expected number of missed winners is
at most S/w. Indeed each boundary prefix F costs at most
r(F)−|X ∩ F| for X. Promote nested prefixes successively,
largest first. Each promotion gains exactly the current deficit and
earlier promotions can only increase the winner count in the next
smaller prefix. Integrating deficits over thresholds in [0,1] costs
at most f(X) by the greedy layer formula and subadditivity of the
maximum basis score. The same holds for Y. Fix a shift attaining
the combined bound.

In each bucket call the labels outside Z the core. Any opposite-shore
core pair with D < t is comparable by the cover, hence has D < w ≤ r.
Join core labels of either shore if D < r.

**Every opposite-shore pair in one connected component is comparable.**
To see this, follow a path from x. Maintain that an opposite-shore
endpoint is within r of x, and that for a same-shore endpoint all
its opposite neighbours within r are within r of x. On a step
between same-shore labels, use the triangle inequality and the
gap from r to t for opposite shores. On a step from the opposite
shore back to x's side, a neighbour of the new endpoint is within
3r of x and the gap again applies. On a step away from x's side
use the maintained neighbour property. This proves the claim.

## Put the cover back

The labels of Z can bridge far components by many short steps.
In a bucket with a core, measure distance to the nearest core point.
Of the J disjoint bands [jh,(j+1)h), j = 1,…,J, take one containing
the fewest labels. Call its labels exceptional. There are at most
e = d/J exceptions in total since all are in Z and b ≤ d.

Attach each label below the band to its nearest core component.
Make all remaining labels one extra block in this bucket. A bucket
without a core is just one block. Outside the exceptions every
cross-block distance within a bucket is at least h. Indeed distance
to the core is 1-Lipschitz. And two attached labels at distance
less than h would have nearest points at distance less than
2Jh+h ≤ r, in the same component. Within any block every
incomparable opposite-shore pair must meet Z.

## Pay for ignoring the interleaving

Let K be the maximum connectivity in N of a union of blocks.
It sums the corresponding bucket maxima. In each bucket start with
a c-maximising greedy scan and separately promote the maximising
union and its complement. The two resulting bases differ in K
places per shore in aggregate, across the cut. Each differs from
the starting basis in at most K places, so loses at most wK score.

The sum of bucket ranks of any mask is at most its original rank
by submodularity. The starting basis maximises c in the original
matroid too. Hence the sum of the two extreme bases' expected
slacks in N is at most S+2wK. Apply (2) separately inside each
bucket. Every short pair across the cut touches an exception, giving

    h(K−e) ≤ L(S+2wK),     K ≤ 2e + 2LS/h.

Concatenate the blocks in each bucket in a fixed order, preserving
the two internal scans. The [interleaving bound](../general/PACKED_FUTURE.md#a-sharp-interleaving-bound)
costs at most 2K misses per scan. We have now reached a common
direct sum of block minors with total misses at most S/w+4K.

In that sum match disagreements by [inversions](../exchanges/INVERSION_MATCH.md)
within each block. Discard pairs using a label whose membership
has reversed against the original two answers. At least
d−S/w−4K pairs remain by the [discard count](../cuts/MASK_TRANSPORT.md#when-the-pairs-must-reverse-order).
Each remaining pair crosses the original shores and reverses in
the original scans since the internal orders were preserved. Thus
it meets Z. Disjointness gives b ≥ d−S/w−4K, proving (3).

[Lean](../../LinearMatroid/IdealRivals.lean) checks the path invariant,
band separation inequality and final loss arithmetic. The rank,
matching and probabilistic arguments here are written proofs.
