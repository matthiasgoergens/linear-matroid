# Screen paired witnesses with two spanning forests

[Caching reciprocal pivots](ACTIVE_PIVOTS.md) removes the degree condition on inactive exchanges between changed labels.

[Lifting rejected witnesses](PIVOT_CLAWS.md) repairs the counterexample and permits any bounded packing of disjoint three-contact stars.

[Triple questions](PIVOT_TRIPLES.md) handle repeated pairs of contacts.
Here is another way to use the pairs. **All distinct pairs can overlap
arbitrarily**, including on dense and high-girth graphs. We impose a
different condition on the common labels.

Fix a reference basis B and the true minimum basis G in a strict order.
Use the fundamental graph at B. Rows belong to B, columns are outsiders.
The changed rows X = B−G lose and the changed columns Y = G−B win.
Write k = |X| = |Y|. Other labels are common.

**Theorem.** The following conditions on this one order suffice for
expected O(n) weight comparisons on an arbitrary matroid.

1. The graph induced by X and Y has maximum degree two.
2. Every common row has at most two **cheaper** neighbours in Y.
   Every common column has at most two **dearer** neighbours in X.

Edges between common labels are unrestricted. So are the numbers of
common labels attached to the same changed label or pair. Neither X
nor Y is given. Charge separately for choosing B if it uses comparisons.
Verify the final proposal in the original matroid by batched extrema.
On failure use the general solver. Interleaving it caps the cost off
promise. Unweighted work is free.

For example use the binary path construction of [triple questions](PIVOT_TRIPLES.md#the-simple-graph-bound).
Take one extra unit row for **every** pair of positions along the path.
The simple graph in that bound is now complete on the columns. The
present theorem applies even if the extra rows instead encode the
edges of any multigraph. One can add arbitrary incidences with more
expensive changed columns provided the answer stays the same.

## The projection lemma

In a current instance suppose C ⊆ Y is a set of certified columns.
Let W be any rows for which **all cheaper neighbours in Y are in C**.
This condition is for the proof. Form the following public problem.

* Take the dual, contract the original outsider columns outside C,
  restrict to C ∪ W and maximise weight. The reference basis is C.
* Keep only the rows in its greedy answer. At most |C| rows remain.

**Every member of W ∩ X remains.** This lemma needs no degree bound.
The danger is that contracting even one more element can suppress a
winner. Here the extra contractions are harmless for a different
reason at each row's arrival.

Indeed in the dual contract the common columns first, just in the
analysis. They all win in the reversed order, so X is now the
greedy answer. The basis of coordinates is Y. A row's fundamental
support is its original neighbourhood restricted to Y.

Consider x ∈ W ∩ X, with dearer labels first. Write H for the
coordinates in Y−C dearer than x and L for the remaining coordinates
in Y−C. Before x, retain just H, the dearer coordinates of C and
the dearer rows of W. Call this set P. The rank gain of x over P
is one by restriction. Every member of P and x itself is spanned
by C ∪ H. Indeed for each retained row every missing coordinate
in its support is dearer than that row, hence dearer than x.

The coordinates L are independent over C ∪ H. Thus adjoining L
adds |L| to both ranks r(P) and r(P+x). The gain stays one. But
P ∪ L is exactly the prefix used to test x in the public problem,
including all the contractions. This proves the lemma.

The projected problem includes the weights of C. Some coordinates
are dearer than a given row and can be essential predecessors.
If every w in W has at most two cheaper neighbours in C, then in
the dual order each w is spanned by earlier coordinates and at
most two others. The [hidden frame algorithm](../graphic/HIDDEN_FRAME.md)
at rank loss zero solves this problem in expected O(|W|+|C|)
comparisons. In our application the two cheaper contacts are
already known. We can certify that there are no more by one
[batched minima](../../THEORY.md#verification-and-sampling) pass
over the other neighbours in C. Then the
[two-forest algorithm](../graphic/PREDECESSOR_FOREST.md) applies
directly, using the other incident coordinates as predecessors.

## Producing many witnesses

Use the row side of the [pairing algorithm](PIVOT_ENDPOINTS.md).
In one round find all row minima and column maxima, including the
centre of each query. These certify winners and losers respectively.
Each changed label must nominate a changed neighbour. Pair rows
within each group nominating the same column y.

For a pair a,b take the fundamental cocircuit of b at the temporary
basis B−a+y. It contains both b and a since B−b+y is also a basis.
Its minimum either settles a common row or gives a second winning
column v. By the [pivot fill rule](CHANGED_PIVOTS.md#why-the-degree-two-bound-survives),
v touches a or b at the old basis. Choose such a row as a witness.
Both y and v are cheaper than it. These witnesses are distinct.
Collect them as W and collect all winning columns from both row
passes as C.

Every witness has now exhausted its allowance of two cheaper changed
contacts, by condition 1 for a changed witness and condition 2 for a
common one. Apply the projection lemma. Retire as common all witnesses
outside the projected answer, all self-nominating rows and the common
row from each successful pair. Thus at most k failed pairs cost a
surviving witness, irrespective of how many different pairs occur.

## Two copies keep the right price inequalities

We must preserve the directional condition. Run a row copy as above,
and a second copy starting in the reversed dual. Each copy handles
its own common rows. Retire a discovered common label in **both**
copies by contracting a common row or deleting a common column in
the local orientation. This only induces a subgraph. Keep separate
records of changed labels removed in each copy. No changed pivot
has to be repeated in the other copy. In a round, compute the two
plans before sharing the new common retirements.

Here is the pivot plan in the row copy. Among rows returned as
column maxima, group by their nominated column. Choose one such
row per distinct nominee. All chosen rows lose and all their nominees
win. There are at least k/2 different rows returned since they cover
Y and each touches at most two changed columns. Thus there are at
least k/4 pivots since each winning column touches at most two
changed rows.

Execute these exchanges as one unordered batch, contracting the
winning columns and deleting their paired rows. For the proof only,
take the pairs in increasing price of the nominated column. A later
chosen row cannot touch the earlier column, by minimality at the
later row. Thus the first pivot does not change any later chosen
row's remaining incidences. Induction shows that every pivot still
uses a row minimum. No sorting comparisons are made.

The degree bound on the changed graph persists by the pivot fill
rule. For a common row z, a new changed neighbour v can arise only
if z loses contact with the pivot column y and the pivot row also
touched v. There is at most one such v. Since y is the pivot row's
minimum, v is dearer than y. So if v is cheaper than z, the lost
contact y was cheaper than z too. The number of cheaper contacts
cannot increase. The reversed copy preserves exactly the other
inequality. This is why the two copies are useful.

## Total cost

In one orientation write a for the number of live common rows and
k for the remaining changes per shore. For p pairs and s unpaired
non-self nominations we have

    2p+s ≤ a+k,    s ≤ k,    a' ≤ p+s+k.

Indeed each pair leaves at most one row plus the witnesses kept by
the projection. Hence 2a' ≤ a+4k and 4k' ≤ 3k. It follows that

    a+k + (2a' + 20k') ≤ 2a + 20k.

Sum in both orientations. The two a terms count every surviving
common label once because retirements are shared. The two k terms
cover the cost of all remaining changed labels up to a constant.
Each pass, including projection, costs expected linear comparisons
in its current ground size. The total is expected O(n). A copy that
reaches the optimum can finish the computation immediately.

## Why a third cheaper contact matters

Take the binary matroid with unit basis rows and the following
three outsider columns. Give all labels the order

    y1 < y2 < y3 < p < q < x < a < b < d.

             y1 y2 y3
          d   1  0  1
          b   0  1  0
          x   1  1  0
          a   1  1  1
          p   1  0  0
          q   1  0  0

The three outsiders win. In the reversed dual the rows d,b,x
win since a = d+b and x escapes their span. The changed graph
is the path y3,d,y1,x,y2,b. The common row a alone exceeds
its two-contact allowance.

Pair x with p and a with q at y1, leaving d unmatched. The two
temporary cocircuit minima are both y2, giving witnesses x and a.
Row minima reveal y1 and y2 only. Projecting to those columns
makes x and a parallel. The projection keeps a and loses x.
Thus even on a binary path it is unsafe simply to omit the condition
on common rows. This example concerns this projection, not a lower
bound on other algorithms.

## Formal scope

[PivotScreen.lean](../../LinearMatroid/PivotScreen.lean) proves the
rank-gain preservation lemma from diminishing returns, directional
fill and degree accounting, and the potential inequalities. The
identification of the projection with the dual prefix, the two-copy
algorithm and its comparison bound are written proofs.

[Binary checks](../../experiments/pivot_screen.py) enumerate all 3-by-2
binary fundamental matrices and strict orders, sample larger matrices,
exercise paths with all pairs attached through six pivot rounds, and
reproduce the counterexample. They use sorting as an oracle inside
the projections, so they test correctness only.
