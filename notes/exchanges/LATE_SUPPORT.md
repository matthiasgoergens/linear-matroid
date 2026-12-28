# Making the last competitor lose

[Strong components after deletion](SEED_COMPONENTS.md) share a rank
budget of k after k exceptions. Matching loss is linear for bounded
component size and for simple directed cycles of arbitrary length.

Take two strict orders P,Q, their minimum bases G,H and the
[reversed exchange graphs](DOT_CELLS.md). Contract common winners
and delete common losers. We keep the same names for the resulting
complementary bases, of size d each. Remove k labels Z from the
graphs. Put X = G − Z and Y = H − Z. Call the components of the
surviving H graph columns, including isolated vertices.

We want to match disagreements by inversions in the same component
of **both** surviving graphs. Here is a test that puts no degree
bound on either graph. Its application below bounds the number of
unmatched disagreements when the H graph is a matching.

## A test with arbitrary masks

Write A for the minor on X ∪ Y fixing Z according to G, and B for
the one fixing Z according to H. For y in Y write N(y) for the
fundamental support in A at basis X. Equivalently keep all surviving
G neighbours of y, including exchanges that do not reverse under Q.

Colour any columns blue. Choose any set W of nonblue x labels.
For every x in W require a blue y with x in N(y) such that

    every other member of N(y) in W or in a blue column precedes x in P.

Then **|W| ≤ k**. All other competitors may occur anywhere.
In particular one can mark blue columns, retain their X members plus
an arbitrary set of nonblue X members and look at the last retained
member of each blue support in P. At most k distinct nonblue labels
can be returned. Indeed take those labels for W. This holds for
every mask, even one chosen after inspecting the exchanges.

### Proof

Move all blue Y labels to the front of P, leaving the rest in order.
Call the resulting order T. In B no new improving exchange at Y
is created. By the [zero crossing theorem](IMPROVING_CUTS.md)
the answers inside nonblue columns are unchanged from P.

Write g = |G ∩ Z| and h = |H ∩ Z|. At P the B answer misses at
most h members of X. Deleting G ∩ Z preserves all surviving winners,
and forcing H ∩ Z can displace at most h more. At T the B answer
contains at most g labels absent from the A answer. Indeed both are
contained in the greedy answer of the restriction to X ∪ Y by
diminishing returns. That answer has size at most d, while A takes
d−g. Thus A at T misses at most g+h = k nonblue X labels.

Now in A move all nonblue X labels outside W to the front. Call
this set F. Every x in W loses. Its witnessing y and all other
members of N(y) now precede it, so the fundamental circuit spans x.

Moving F forward costs at most the number of previously missing
members of F. More explicitly, no label outside F can become a new
winner since it only gains predecessors. The total number of winners
is unchanged. Hence the number of W winners before the move was
at most the number of F losers. Adding the original W losers gives
the claimed bound. This is why the mask is free.

## A quantitative consequence

Take a list of m proposed witnesses (xᵢ,yᵢ) with distinct xᵢ,
xᵢ ∈ N(yᵢ), and endpoints in different columns. Write

    Lᵢ = {x ∈ N(yᵢ) : P(xᵢ) < P(x)}.

First exclude proposals where Lᵢ meets the column of yᵢ. These
cannot pass the test with that witness. On the rest, still numbered
1 through m, form an undirected conflict graph. For distinct i,j
join them if either direction of the following rules holds.

* xⱼ belongs to Lᵢ.
* The column of yⱼ contains xᵢ or a member of Lᵢ.

Any independent set passes the test. Colour the columns of its
witnesses blue and take its x labels for W. Thus if there are e
conflict edges,

    m² ≤ k (m + 2e).

For a short proof repeatedly select a vertex of minimum degree and
remove its closed neighbourhood. The selected vertices are independent.
A batch of size s removes at least s(s−1)/2 edges since each removed
vertex had degree at least s−1. Thus the sum of squared batch sizes
is at most m+2e. Apply Cauchy-Schwarz using at most k batches.

## When the H graph is a matching

Suppose only the surviving reversed H graph has maximum degree one.
Start with a [feasible inversion matching at G](EXCHANGE_PACKING.md)
before removing Z. At most k of its pairs are hit.

For each remaining y check whether its H partner, if present, is
also a reversed G neighbour. If so use that common edge immediately.
All these answers are disjoint because the H graph is a matching.
For the remaining m labels yᵢ, take the original feasible partners
xᵢ as **test witnesses**. These xᵢ need not be available for the
output matching. They are distinct and survive, which suffices.

Every witness has endpoints in different columns. Moreover **no
proposal needs to be excluded**. The only possible X label in the
column of yᵢ is its H partner. Such a partner follows yᵢ in Q, so
if it belonged to N(yᵢ) it would already give a common edge.

Only count late competitors in the following set V, the union of
the proposed x labels and the H partners of the proposed y labels.
Put ℓ = Σᵢ |Lᵢ ∩ V|. Each such competitor accounts for at most
two conflicts from i, one as an x label and one as an H partner.
The column containing xᵢ accounts for at most one further conflict.
Consequently

    e ≤ m + 2ℓ,       m² ≤ k (3m + 4ℓ).

If ℓ ≤ a m, the matching loss is at most k+m ≤ (4+4a)k.
No bound is needed on earlier competitors, or on later competitors
outside V. In particular superlinear loss requires diverging average
late competition among the unresolved proposals for **every** choice
of the initial feasible matching.

If both surviving graphs are matchings, the witnesses are among the
ordinary bad pairs. A late competitor x other than the paired xᵢ
must then satisfy

    P(xᵢ) < P(x) < P(yᵢ),       Q(x) < Q(yᵢ) < Q(xᵢ).

These are direct exchanges. The [restoration argument](RESTORE_TEST.md)
instead counts paths through intermediate pairs. The two tests
constrain the same examples in different ways.

## Verification scope

[Lean](../../LinearMatroid/LateSupport.lean) proves the forcing charge and
the comparison of the two scans given the spanning witnesses. It also
checks the sum-of-squares bound from the batch counts. The column
reduction, witness construction and graph arguments are written proofs.
The test concerns two possible weight orders. It does not assume that
an optimisation algorithm has learnt either order.
