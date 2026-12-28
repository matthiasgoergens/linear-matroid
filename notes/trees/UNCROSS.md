# Which matroids let us draw the exchanges without crossings?

[Repair at increasing radii](../repair/RADIUS_REPAIR.md) gives expected linear
comparisons for matching and linkage networks with controlled growth.
The graph condition only concerns the original presentation. Each
recursive minor can use a larger radius.

[Local prices](PRICE_BRIDGE.md) allow arbitrarily scrambled weights
on both sides of a nested exchange matching. One deterministic
transcript serves monotone price assignments on every interval.

[Local peeling](LOCAL_PEEL.md) produces a sorted list for every
interval simultaneously. For exchanges only one endpoint needs
to be on the list. The other can lie anywhere in that interval.

[Deterministic chain joins](CHAIN_JOIN.md) certify almost all of
every monotone subsequence simultaneously in linear comparisons.
The local version limits disagreements on disjoint intervals even
when their relative order is arbitrary.

The [interval release algorithm](RANGE_RELEASE.md) suggested looking at
the **disagreements** between two possible answers in the public slot
order. Here is a structural test on an arbitrary matroid with a fixed
cyclic order. Cutting the circle anywhere gives the same crossing test.

**Theorem.** The following are equivalent.

1. For each ordered pair of bases G,H there is a noncrossing perfect
   matching between G−H and H−G. Each matched b,x with b in G admits
   the individual exchange G−b+x.
2. No circuit and disjoint cocircuit alternate. That is, one cannot
   find four distinct labels a,b,c,d in cyclic order with a,c in the
   circuit and b,d in the cocircuit.
3. Among sets of basis size, the inequalities |B ∩ I| ≤ r(I) on
   circular intervals I alone characterise the bases.

Moreover on such a layout **any existing symmetric or strong matching
can be made noncrossing**, retaining its guarantee. Symmetric means
the individual exchanges work at both ends. Strong means every choice
of one endpoint per pair, together with the common elements, is a
basis. The theorem's first clause alone only asks for one-sided
exchanges. We give a self-contained proof and make no priority claim.

## A four-label obstruction

Suppose alternating C,D exist as in 2. Inside the hyperplane E−D
extend C−c to a basis F. Then G = F+b and H = F−a+c+d are bases.
Indeed a can be replaced by c inside the hyperplane, and either b
or d completes a hyperplane basis. At G the fundamental circuit
of c is C, so c cannot replace b. This forces both crossing edges.
Thus 1 implies 2. Contract F−a and delete all remaining labels except
a,b,c,d. The resulting rank-two minor has circuit {a,c} and
cocircuit {b,d}, since {a,c} is a rank-one hyperplane. All four
mixed pairs are bases. The pair {b,d} may or may not be a basis.
For example, take a=c=(1,0), b=(0,1), d=(1,1) over the binary
field. Only {a,c} is parallel. Thanks to Claude's audit for
catching the earlier overstatement.

## An interval proof using gaps

Assume 2. Take any circuit C. Partition E−C into the gaps between
successive members of C around the circle. For a singleton use just
its complement. Every cocircuit of M/C is a cocircuit of M disjoint
from C. It lies in a single gap, since two different gaps would give
an alternation. Hence M/C is a direct sum across the gaps. Indeed
its dual has no circuit crossing that partition.

For each nonempty gap A apply the proposed inequality to its
complement, a circular interval. For a proposed basis B this gives

    |B ∩ A| ≥ r(E) − r(E−A) = r_{M/C}(A).

Sum over gaps. Their ranks add to r(E)−r(C), so |B ∩ C| ≤ r(C).
This forbids every circuit and proves 3. Only sets of size r(E)
are being tested here.

## Uncrossing without losing a guarantee

Start with any one-sided matching. One always exists. For a subset X
of H−G let N be the union of its fundamental circuits at G restricted
to G−H. Then (G ∩ H) ∪ N spans X, while (G ∩ H) ∪ X is independent.
This gives Hall's inequalities.

Suppose two chords cross. Of the two uncrossed pairings exactly one
still pairs opposite colours. Use that one. For any interval tight at
G, membership of either entrant forces membership of its old partner.
If exactly one entrant belongs, both partners must belong, since
otherwise the interval picks exactly two alternating positions.
Thus the same implications hold for the new partners. A nontight
interval tolerates one extra element. This proves individual exchange
by 3. Apply the argument also at H to preserve symmetric exchanges.

For strong exchanges the maximum possible occupancy of an interval is
its common elements plus the number of pairs meeting it. This number
cannot increase. If the interval met just one old pair it contained
at most one of the four endpoints, by nonalternation. All other
cases are immediate. So every new transversal satisfies 3.

To see termination, give a chord of clockwise length t on n positions
cost t(n−t). For successive positive gaps p,q,r,s around the four
endpoints, uncrossing decreases total cost by 2qs or 2pr. This proves
1 and both preservation statements.

## What a comparison algorithm gets

For [interval jobs](RANGE_RELEASE.md), matchings of two occupied slot
bases to all jobs give a strong exchange matching. Superpose the two
assignments, keeping duplicate edges. The alternating paths pair
the differing slots. Toggling any subset of the paths preserves a
full assignment. Complementing bases preserves the strong property,
so this works also for ordinary interval quota matroids by the
dual presentation in that note. The property passes to minors by
lifting two bases with the same contracted basis and no deleted
elements, and the induced circular order preserves noncrossing.

Consequently if two strict orders P,Q give different minimum bases
G,H in these classes, **all** disagreements can be paired without
crossings, and on every pair b,x we have

    b before x in P,      x before b in Q.

This follows by optimality at both ends *after* uncrossing. Merely
uncrossing a [one-sided inversion matching](../exchanges/EXCHANGE_PACKING.md)
would not justify retaining the second inequality.

There is a useful quantitative version. Suppose that on each minor
we can choose a public linear layout in which each pair of bases has
a symmetric noncrossing matching of nesting depth at most d. No
matching needs to be given. The sum of the lengths of such a matching
is at most (n−1)d, since the arcs crossing any one cut are nested.
In fact the bound on total length alone suffices, without planarity.

Sort overlapping windows consisting of two consecutive blocks of
width max(1,96d), clipping the last block and sorting a lone block
too. This takes O(n log(2+d)) comparisons. Compute the basis for any
extension of the transcript for free. Every disagreement pair with
the true basis must span more than the width, since shorter pairs
were compared or ordered by transitivity. Thus at most n/96 winners
are missed. [Repair](../repair/PREDICT.md) gives the exact answer in expected
O(n log(2+d)) comparisons, using complementation on dual calls.
The layout and best integer bound can be found by unweighted search.

The unresolved case includes deeply nested arcs. A public cut through
many such arcs would let us use the two-list searches in
[Prefix unions](PREFIX_UNIONS.md) on ordinary interval quotas.
The arcs depend on the answers, so choosing cuts cheaply is a
separate problem. Noncrossing alone gives no depth bound.

[Lean](../../LinearMatroid/Uncross.lean) checks the local load and tight-row
arguments, colour compatibility, strict potential decrease and the
long-pair count. The global equivalence and algorithm are written proofs.
