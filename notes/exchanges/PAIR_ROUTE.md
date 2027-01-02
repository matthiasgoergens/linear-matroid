# Finding the best two coordinates without enumerating pairs

[Sparse endpoint search](SPARSE_ROUTE.md) extends the result to any fixed number of terms, including unknown coefficients.

[Rank-only pair search](RANK_PAIR.md) removes the field assumption by sharing the mate searches across different contractions.

[Deadline probes](DEADLINE_PROBE.md) optimise over all predecessors
once we name two coordinates. Here we also choose the coordinates.

**Theorem.** On any represented matroid, one round of the deadline
update with **all possible pairs for every row** takes expected O(n)
weight comparisons. The field is arbitrary. We use the preceding
two-endpoint explanations, as supplied by the deadline construction.
We neither sort the current prices nor try all pairs in the comparison
tree. Structural and field operations are free. Every old report
survives and the matching bound applies with these improved deadlines.

The algorithm works even if a different pair is best for each row.
This is one simultaneous update from the old prices. It does not
bound the number of rounds or guarantee that all rows reach their
true prices.

## The table problem

Store r distinct vectors over a field. The m coordinate positions
(dates) have a hidden strict order. At each date, refining the
partition of the vectors by agreement so far **splits at most one
class, and into two**. There can be dates that split nothing.

For each of q external vectors h, with given nonzero field elements
f,g, find a pair a,b of stored vectors that maximises the first
disagreement of

    f a + g b   versus   h.

Later is better, infinity means equality, and a=b is allowed.
Coefficients can differ across queries. The comparison cost is
expected O(m+r+q). In the binary case this searches sums modulo two.

**Why the split condition helps.** At every prefix the distinct
class vectors are affinely independent. Initially there is just one.
A split creates two copies of one old point differing in the new
coordinate. In any affine dependence, projecting back shows that
the coefficients at those copies sum to zero and all others vanish.
The new coordinate then forces both to vanish.

Consequently a prefix of a two-term sum determines the total
coefficient in each prefix class. Indeed the totals sum to f+g
in every representation. If both endpoints are in one class and
f+g=0 the totals vanish and any collapsed pair gives the same sum.
Otherwise the occupied classes are determined, with the two roles
interchangeable for distinct classes only if f=g.

In particular two candidate sums can first differ **only at a
split date**. Dropping all other dates is safe even with external
targets. If a candidate strictly beats another, their first
difference is the loser's mismatch, and it is retained. This works
again after restricting the stored set, where fewer dates may split.

## One sample layer

Use the [table search algorithm](../projections/TABLE_ROUTE.md)
to build a tree on the stored vectors. Each edge carries its first
difference and the earliest label on a path gives the first difference
of its endpoints. At each split date j exactly one tree edge carries
j, since cutting those edges increases the number of components by
one. Keep just these r−1 dates. Prefix tests on any requested pair
before j use one path minimum including j itself.

For r=1 return the repeated vector. Otherwise take a uniform sample
of floor(r/2) stored vectors. Recursively answer the **same** q
queries on that sample. Build its ordinary one-vector search and
tree on the current split dates. For every nonsampled vector find
a closest sample vector and their first difference. This departure
labels the largest prefix class containing the vector but missing
the sample. Indeed the parent contains its anchor. Group by
departure alone, since only one class splits at that date and only
one child of a represented parent can be empty of sampled vectors.

For a query let a,b be the recursive answer. Find its first mismatch
j on the current split dates. If none, keep it. Let u,v be the
ends of the tree edge dated j, representing the two children of
the splitting class C. We need to decide whether it is possible
to match the target through j.

* If a,b are in the same class before j and f+g=0, the old sum
  through j−1 is zero. To change the bit or field element at j,
  try (u,v) and (v,u).
* Otherwise retain each endpoint outside C and try either u or v
  for every endpoint inside C. Swapping equal coefficients makes
  no difference.

These are all possibilities by the class totals. The tests take
three prefix queries (a,b), (a,u), (b,u) and free field operations.
If improvement is impossible, keep a,b. A split represented on both
sides in the sample also needs no work, since any improvement would
already have been available there.

**The missing child rule.** When improvement is possible, every
improving pair uses a sample-free child of C. Otherwise replace
each endpoint by a sample row with the same prefix through j,
contradicting sample optimality. For a parent containing no sample
row both children are contained in the same maximal sample-free
class. So in all cases one known block contains an endpoint of
**every** improving pair. If j occurs among the departures use
that block. Otherwise C is entirely unsampled and either u or v
gives its enclosing block.

For each z in this block fix the first endpoint to z and use ordinary
one-vector search on the full layer for (h−f z)/g. Also try the other
role when f differs from g. This gives a best possible mate for
each trial. Choose the best trial by batched first disagreements
and batched maxima, handling exact matches separately. Some trial
attains the full optimum. This finishes the induction.

## Paying for all queries on every level

Fix a best full-layer pair **before drawing the sample**, with any
tie rule. Whenever the algorithm searches a block, this fixed pair
improves on the sample and has an endpoint there. For a fixed
endpoint the probability that its sample-free block has size at
least t is at most exp(−t/3). The smallest prefix class containing
it with at least t members would have to miss the sample. Use size
zero for sampled endpoints. Thus the expected number of trials is
O(q), even if the same block is searched many times. This is why
we test whether improvement is actually possible before expanding.

All searches can be batched. On r current vectors, after reducing
to split dates, any batch of Q extrema costs expected
O(r log₂(2+Q/r)) by [shared extrema](../../THEORY.md#verification-and-sampling).
This also bounds the ordinary search phase. In the
[stored search](../projections/TABLE_ROUTE.md#searching-with-only-the-departure-labels)
each internal layer of size l uses a constant number of batches on
O(l) labels with O(l+Q) sets. Bounding each cost by O(l+√(lQ))
and summing over geometrically shrinking l gives O(r+√(rQ)).
Structural work, including looping over trials, is not charged.
The ordinary search can be built afresh independently of the trials.
Jensen's inequality gives O(r+√(rq)) expected local comparisons.
The top tree costs an extra O(m+r) before date reduction. Lower
layers receive at most their parent's size in dates. Summing the
geometric series over the pair recursion proves O(m+r+q).

## From matroid deadlines to the table

Work in the dual, maximising the old deadline order, with its strict
tie rule. Write A for the solved dual basis and O for the original
coordinate basis. Express every label in coordinates of A. Dates
are A in **increasing** deadline order, reversing the strict dual
scan. Use the O vectors plus zero as stored rows, and every row x
outside O as a target. Normalise every nonzero vector by its first
nonzero coordinate, found by one shared minima batch. Leave zero
unchanged.

A date prefix retains some coordinates of A. Its projection is
contraction of the remaining A labels, which span exactly the
corresponding dual greedy prefix. In that contraction O consists
of loops and independent parallel classes. Initially it is a basis.
Each new greedy label is spanned modulo its predecessors by at most
two O coordinates. A rank increase therefore either grounds one
class or merges two. Indeed in the basis of class representatives,
contracting a vector with one nonzero coordinate kills that
direction, and contracting one with two identifies those directions
up to scale. No other classes change.

Reversing the scan gives exactly one binary split per date,
including the zero class. Normalisation makes parallel nonzero
prefixes identical. The distinct nonzero prefixes are independent.

For x we want the longest prefix on which x is spanned by two stored
rows. At threshold t, earlier dual labels of deadline at least t
span precisely the coordinates removed by keeping dates strictly
below t. Thus a pair with longest prefix is optimal for the deadline
probe, even with repeated prices. A strict first difference inside a
price tie only refines the answer.

### Choosing the coefficients

In the binary case simply use f=g=1. A zero endpoint lets us use
one row, and a repeated endpoint gives zero. Over any field first
find a closest single row a and the first disagreement j with the
normalised target h. Exact matches are finished. The following
rules determine a single coefficient pair for every query where
two endpoints can improve. Here u,v represent the split at j.

* If a has zero prefix before j, the target first becomes nonzero
  at j. The split cannot be in the zero class, since then a new
  normalised row would agree through j. We must use the two children
  of the split with opposite coefficients. Take
  f = h[j]/(u[j]−v[j]) and g = −f.
* If a has nonzero prefix and belongs to the splitting class, its
  two children must share total coefficient one. Take
  f = (h[j]−v[j])/(u[j]−v[j]) and g = 1−f.
* If a has nonzero prefix and the zero class splits, the new nonzero
  child starts with one. Take f = 1 and g = h[j]−a[j].
* Otherwise a different nonzero class splits. Improving needs a
  term in a's class and two cancelling terms in that other class.
  Keep the single answer.

These follow from independence of the nonzero prefix classes.
The nontrivial coefficients are nonzero by maximality of the
single answer. Any pair matching through j must use the stated
coefficients up to swapping, so the fixed-coefficient search
suffices. The prefix tests compare a and u with zero and each
other. No enumeration of the field is needed.

Use the selected coordinates, omitting zero, in one batch of
[deadline probes](DEADLINE_PROBE.md). This obtains actual predecessor
sets as well as all optimal deadlines. The total expected comparison
cost is linear.

## Verification and remaining scope

[Lean](../../LinearMatroid/PairRoute.lean) checks binary prefix rigidity,
the missing-child implication and the construction of an improvement
when the split is usable. The sampling cost, field extension and
application to matroids are written proofs.

[Prototype](../../scripts/pair_route.py) uses batch extrema oracles.
[Binary tests](../../scripts/check_pair_route.py) compare against
exhaustive search on 840 ordered cube tables with all queries and
1,000 binary deadline instances. [Prime-field tests](../../scripts/check_pair_field.py)
check fixed and optimised coefficients on 100 random tables each
over fields of sizes 2, 3, 5 and 7. The tests use scans for extrema.

For an abstract matroid the partition statement still holds. The
missing step is sharing the one-endpoint searches after fixing a
different endpoint for every trial. The field argument changes the
target and reuses the same table. Also, even on binary matroids
we have no general bound on the total cost of repeated updates.
