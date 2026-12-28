# A single matching covers every mistaken label

[Choosing which predictions to keep](../certificates/WITNESS_CUT.md) combines two
witness tests with a bipartite cover. On a binary family the joint
bound saves a linear number of rows where either test alone saves none.

Take a comparison transcript P, a guessed extension p with greedy basis
H, and the true extension q with greedy basis G. Use cheap-first orders.
Draw the same hidden bipartite graph D as in [exchange cover](EXCHANGE_COVER.md).
Join x in H to y outside H if

* they are a [possible exchange](SWAP_COMPONENTS.md) under P,
* x precedes y in p, and y precedes x in q.

**Theorem.** One matching in D touches every member of H △ G. Each of
its edges touches at least one such member. The same holds if we use
every comparison common to the two orders as P.

The [three-chain example](EXCHANGE_GRID.md) has d errors on each side
and only k = O(√d) disjoint edges between the two error sets. Our
matching must then use at least 2d−k edges, including at least 2d−2k
correct labels. This explains exactly where the extra partners come
from. The theorem concerns the existence of the matching. It does
not require the algorithm to know G.

## Two legal squares

Call H − G the extra rows and G − H the missed columns.
Use strict prefixes and write p(x) for the set before x in p here.

**Blue.** For each missed y start with q(y) and add labels in p order
until y stops raising rank. Call the triggering label x. The witnessing
set is p(x) ∪ q(y). This is the [previous matching](EXCHANGE_COVER.md).
It covers all missed columns.

**Red.** For each extra x start with the empty set and add just the
members of q(x) in p order until x stops raising rank. It starts live
because it wins in p and ends dead because it loses in q. Call the
trigger y. The witnessing set is

    S = p(y) ∩ q(x).

We have y before x in q. The drop cannot happen before x in p, since
x wins even over its entire p prefix. Thus x precedes y in p. Both
are available at S, an ideal of P. The drop means

    r(S+x) + r(S+y) > r(S) + r(S+x+y).

By symmetry y loses over S+x, hence also over p(y), so y is outside H.
For fixed y, scanning p(y) in q order gives the unique drop for y at x.
Thus no column is used twice. This is the dual construction expressed
using just the original rank.

**Combine.** Switch to red at all rows with no blue edge. Whenever
a switched row's red column has a blue partner, switch that row too.
At closure take red at switched rows and blue elsewhere, omitting
missing edges. The closure prevents collisions at columns. Every extra
row is covered in either state. Every discarded blue edge has a red
replacement since its row could only have switched via that column.

## Pricing a prediction

For arbitrary nonnegative penalties w on the labels, the total penalty
on mistaken labels is at most the maximum matching price in D with
edge price w(x)+w(y). One can restrict this graph further by requiring
a legal witnessing ideal containing p(x) **or** contained in p(y).
The blue and red witnesses respectively justify the two alternatives.

For fixed p, all conditions except the q comparison are public.
[Priced witnesses](../certificates/PRICED_WITNESS.md) therefore give an always valid
upper bound on the mistake penalty in expected O(n) comparisons, with
expected bound at most 34 times the matching price. As usual this
approximates the certificate, which can be loose. For example for any
vertex cover K of D, the mistakes outside K have distinct partners
inside K. The total number of mistakes is at most

    |K| + number of mistakes inside K.

This permits separate estimates on a set where the guesses are
particularly reliable. The claim holds simultaneously for all K.

## Two maxima per outsider for a target set

Suppose we care about the errors in a specified S ⊆ H. There is a
different filter that can discard even more outsiders. Form F by
adjoining to P the arcs x → y for every exchange H−x+y feasible at H,
from rows to outsiders, and closing transitively. It is acyclic since
p extends it. Every extension still gives H, since every outsider has
its fundamental support before it.

For each y outside H use these two public lists of members of S.

1. The possible partners of y under P.
2. The strict F predecessors of y.

Retain y only if **each list contains a label dearer than y**. An
empty list fails. Use one [batch of maxima](../../THEORY.md#verification-and-sampling)
on all lists with y included. This costs expected O(n) comparisons.

**Target bound.** The number of retained outsiders bounds |S − G|.
In fact each mistake x in S can be assigned a distinct retained y
from its possible exchanges. Moreover a witness z on the second list
can be taken at least as dear as x. No sorting of S is needed.

**Proof.** For analysis assign each label the latest true position of
any weak F predecessor in S, or zero for none, numbering from one.
These scores are nondecreasing on F. Sort by increasing score, using
p to break ties. This extension still has basis H. Apply the red
matching using this new guessed order. For a mistake x in S the
partner y precedes x in q. Also y's score is at least x's score,
which is at least x's true position. Thus y passes both tests. The
algorithm never computes the scores or the new order.

For example take the binary columns 5,6,12,15,14,13,1 in decimal
encoding, indexed 0 through 6. Let p be index order, q be 2156304,
and P generated by 1<3, 1<4, 1<5, 2<5, 5<6. Here H = {0,1,2,4}
and G = {1,2,3,5}. For S = {1,4} the first test keeps {3,5} and
the second keeps {5,6}. Together they certify at most one mistake,
which is tight. Counting outsiders with an improving feasible exchange
to S alone gives two as well.

The same method works for predicted losers by reversing and dualising.
For many simultaneous target sets, use [sparse maxima](../batches/SPARSE_MAXIMA.md)
with the outsider as the guess. If K individual lists pass, counting
both tests separately over all requests, the expected cost is
O(n log(2+K/n)). One can test the cheaper family first and apply the
second only to survivors.

[Lean](../../LinearMatroid/ExchangeSaturation.lean) proves the two-sided
matching from the rank axioms via row and column uniqueness, coverage
and soundness. It also proves the target injection for scores satisfying
the maximum properties and a precedence order preserving the basis.
The construction of F, comparison costs and applications are written
arguments. This does not yet give a prediction with small error on
every matroid.

[Finite checks](../../scripts/check_exchange_saturation.py) verify the example and
search for both matchings independently on 2,000 random binary
instances, testing every subset of the predicted basis.
