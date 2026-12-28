# What an exceptional set can disconnect

[Adjacent swaps](ADJACENT_BUDGET.md) give O(k) matching loss at
bounded precedence height in the disjoint-pair case. A binary family
with two genuine optima needs arbitrarily many common orders but
only one adjacent-swap test order.

Take two strict orders P,Q with greedy bases G,H. Contract common
winners and delete common losers. From here on all ranks and graphs
are on this reduced matroid, where G and H are complementary. The
residual fundamental graphs are induced, so every surviving path
we find lifts. Write d = |G| = |H| after the reduction.

Use the [canonical dot matching](INVERSION_MATCH.md) on this matroid.
It matches every b in G with a unique y in H. Each dot is an inversion.
Remove a set Z of labels from the [two reversed exchange graphs](DOT_CELLS.md).
Call a dot with surviving endpoints **broken** if its endpoints are
disconnected in at least one of the surviving graphs.

**Theorem.** The broken dots split into at most

    λ(Z) = r(Z) + r(E−Z) − r(E) ≤ |Z|

sequences. In each sequence, reading b in increasing P order, its
partners y appear in **decreasing Q order**. This holds simultaneously
for failures on either side, without a degree or run bound. The matching
is fixed before Z is chosen. The partition into sequences can depend
on Z.

For example, among any dots with both coordinates increasing, at most
λ(Z) pairs with surviving endpoints break. In the [two-hub example](DOT_CELLS.md#two-hubs-can-spoil-every-canonical-pair)
the hubs are parallel, λ = 1, and all the surviving dots break. Their
second coordinates are indeed decreasing. This explains how a small
separator can disrupt an arbitrarily large canonical matching.

## Where to charge a dot

Put U = E−Z. For S ⊆ U track the remaining rank of the exceptions

    g(S) = r(S ∪ Z) − r(S).

By diminishing returns g decreases weakly from r(Z) to r(E)−r(U).
For the dot b,y take S to be the union of the strict P-prefix before b
and strict Q-prefix before y, with Z removed.

**Claim.** A broken dot forces g(S) > g(S ∪ {b,y}).

Suppose instead that the two values agree. Then g is constant on
the whole square. On each edge V → V+z of the square the marginal
of z is the same over V and over V ∪ Z. By diminishing returns it
is the same over V ∪ C for **every** C ⊆ Z. In particular the dot
test, which says that adding b raises rank before adding y but not
after, has the same outcome under every fixing of Z. For the
original dot use the exceptions actually present in the prefix union.

Now fix Z according to G, contracting its winners and deleting its
losers. The surviving G labels still form the P optimum and the
fundamental graph is induced. The dot need not be part of a matching
between complementary bases in this minor. The [single-dot argument](DOT_CELLS.md#why-the-same-pairs-work-on-both-sides)
already joins its endpoints by reversed exchanges at that P optimum.
Fix Z according to H instead and transpose the dot. This gives the
second connection, proving the claim.

Assign each broken pair the integer g(S). These integers lie in

    r(E)−r(U) < g(S) ≤ r(Z).

If b precedes b' in P and y precedes y' in Q, the later square
starts at a superset of S ∪ {b,y}. So the integer strictly decreases.
Equal integers therefore give the required decreasing sequences.

[Lean](../../LinearMatroid/DotLayers.lean) proves the connectivity claim
directly from rank axioms using cuts constant on surviving reversed
edges (`safe`, `drop`), and verifies the range and ordering of the
integers (`range`, `decreasing`). It uses the generalised support
cut lemma `parallelCell` in [DotCells](../../LinearMatroid/DotCells.lean).
The statement about individual dots does not require complementary
bases. The preliminary reduction ensures all matching paths have just
one dot.

## A quantitative matching bound

Write w for the longest decreasing subsequence of the partner positions
Q(y), read in P order of b. We can retain at least

    d − |Z| − w λ(Z)

disjoint inversions inside the intersections of the surviving components.
More precisely, one may subtract the maximum size of a union of λ(Z)
decreasing subsequences instead of the product. One may also handle
any collection of dots separately. This is useful when a few very
long subsequences account for a small part of the input.

This estimate and [promotion depth](BATCH_CELLS.md) measure different
things. Independent pairs can come in opposite block orders, giving
w = d but one promotion level. In the triangular example with d levels
the dots pair equal indices and w = 1, even though the unmodified
promotion estimate pays for every level.

## An unweighted test for isolated pairs

In the [pair setting](PAIR_BUDGET.md), keep s surviving pairs bᵢ,yᵢ
and use A,B as there, so t = d−s ≤ k labels on each shore were put
aside. Write Z' for these 2t labels. Here we can **vary the two orders**
to find useful increasing sequences. On the surviving labels require

* P' puts every A fundamental neighbour b before its outsider y, and
  keeps every B exchange across different surviving H components in
  the direction y before b.
* Q' puts every B fundamental neighbour y before its outsider b, and
  keeps every off-diagonal A exchange in the direction b before y.
  Also put yᵢ before bᵢ for every i.

The original restricted orders meet these constraints, using global
optimality at G as well as H. In A the two greedy bases are all b and
all y. For the latter use the triangular argument of the pair bound.
The reversed A graph at the b basis consists of isolated pairs. Thus
by the dot theorem **every** admissible choice gives precisely the
same diagonal dots in A.

For a pair whose ends lie in different surviving H components, its
dot cannot persist in B. Indeed B has all y as its Q' basis, and
the transposed single-dot argument would connect its ends by reversed
exchanges there. These edges stay inside the prescribed components.
Therefore g for Z' must drop across this square, by the same constancy
argument, now comparing two fixings rather than the original order.

In particular if a subset of indices can occur in the same order
among the b in P' and among the y in Q', it contains at most λ(Z')
bad pairs. This is an unweighted test. Project the two constraint
DAGs by reachability onto the respective named endpoints of that
subset. Identify the two copies of each index. A common order exists
exactly when the union of the projected DAGs is acyclic. Indeed any
topological ordering of the union can be imposed in each original
DAG without creating a cycle. Reachability must include paths through
unselected vertices.

If c such subsets cover all bad pairs, even using different orders
for different subsets, the loss is at most

    t + c λ(Z') ≤ (1+2c) k.

This gives linear loss at bounded cover size. The [binary construction](INTERVAL_FACTOR.md)
cannot refute it. Its paired comparisons hold but the required P'
constraints are inconsistent already in a height-one copy. The A
arc b_L → y_R, the B arc y_R → b_T, the paired arc b_T → y_T
and the B arc y_T → b_L form a cycle. The [opposed chains example](ADJACENT_BUDGET.md) rules out a universal
constant bound even for two genuine optima.
