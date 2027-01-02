# Three rows cancel two columns

[Projecting witnesses](PIVOT_SCREEN.md) handles arbitrary graphs of pairs under a directional two-contact condition.

[Pairing repeated nominations](PIVOT_ENDPOINTS.md) pays for every
common label attached to two changes. One more batch lets us count
**distinct pairs of attachments**. This works over arbitrary matroids,
even if no representation is known. There is a further saving when
many pairs form small dense subgraphs.

## The simple graph bound

Use the same notation. The difference graph at the reference basis
has maximum degree two on the changed labels D. Define a simple
graph J on D. Join i and j if some common label touches both in the
original fundamental graph. Include all pairs witnessed by a common
label, even if it has more than two neighbours in D. Let e(A) count
the edges induced by A in J.

**Theorem.** Expected O(n) comparisons suffice if J has bounded
arboricity. More generally it suffices that for fixed C > 0 and
δ in (0,1] we have e(A) ≤ C n^(1−δ) |A|^δ for all A ⊆ D. The algorithm need not see J. As before, verify
the lifted answer and fall back on failure.

For example, start from unit rows, add outsider columns whose
projection on some k rows is the invertible bidiagonal path of
[certified pivots](CHANGED_PIVOTS.md), and place all outsiders
first, the extra rows next and those k rows last. The extra rows
therefore stay. Give arbitrarily many extra rows the same pair of
nonzero column positions. Even a forest of different such pairs with
unbounded multiplicities satisfies the theorem. The multigraph
condition alone in the previous bound need not hold.

## From one failed pair to one witness

Use exactly the same pairing and pivot schedule as before, with an
extra batch before committing the pivots. All tests in this batch
refer to the current basis before the round's pivots.

If a pair question for rows a,b with common nominee y returns
neither row, it returns a second certified changed column v adjacent
to at least one of them. Choose one such row as a witness with
key {y,v}. Every failed pair gives a distinct witness. Do the same
on the other side. Group witnesses by key and partition each group
into triples with at most two leftovers.

**One question settles at least one row in each triple.** Hold all
rows outside the triple fixed. Together with the two columns of the
key, these have rank at most r−1 for current rank r. Extend their
span to a hyperplane by adding reference rows as necessary. Find
the cheapest element outside it. This is a cocircuit minimum, hence
a winner.

* If a row, it is one of the triple and keeps its status.
* Otherwise it is a third changed column. It must touch some row
  of the triple since the other rows are in the hyperplane. That
  row touches three changed columns, so it must be common under
  the degree promise. We know which rows it touches.

Retire one such common label. Use dual questions on the other side.
The triples are disjoint and disjoint from all successful pairs.
The tests together cost expected O(m) comparisons by shared extrema.
An attempted common retirement contradicting an existing certificate
aborts the speculative run. As before the degree bound holds in
the current difference graph by the pivot fill rule.

## Accounting for distinct keys

Let g be the number of distinct keys in the round. For p pairs, s
singletons, f failures and t triples,

    2p+s ≤ m,   s ≤ 2k,   f ≤ p,   f ≤ 3t+2g,
    m' ≤ 2p+s − (p−f) − t.

Here self-nominations leave unconditionally. Thus

    6m' ≤ 5m + 2k + 4g,
    m + (6m' + 8k') ≤ 6m + 8k + 4g.

At most 2k keys come from changed witnesses. For common witnesses
we claim at most e(A) keys, using the same set A of at most 10k
original vertices from [the endpoint argument](PIVOT_ENDPOINTS.md#where-two-surviving-contacts-came-from).

The point to check is that the *same* original pair cannot explain
two different keys in the round. Initially each changed vertex is
its own destination. In a pivot of row x and column y, redirect
every origin currently ending at y to the unique other surviving
changed neighbour of x, or to nowhere if there is none. Do the dual
update for origins ending at x. Use pre-pivot neighbours for both.
A vanished contact need not be represented. Any **new** contact
inherited from y by the walk construction must go to this very
destination, independently of the common row. Unchanged contacts
keep their origins. Thus each key of a common witness is the image
of a pair in J[A] under one common function. This proves the claim.
Summing the potential inequality and using geometric decay of k
proves the theorem.

## Larger batches and an obstruction to this particular approach

Fix an integer b ≥ 3. Within each polarity repeatedly take any
set of at most b remaining witnesses whose keys together use fewer
vertices than the number of witnesses. Remove that set from the
pool and settle one member with a single hyperplane question as
above. All groups can be chosen before the comparisons. If l
witnesses remain, we settle at least (f−l)/b labels across the groups.
Hence 2b m' ≤ (2b−1)m + 2k + 2l.

Leftovers have multiplicity at most two per key. Take one common
witness per distinct remaining key with a common witness. Lift
each key to an original edge of J[A] as above. Every subset of at
most b lifted edges uses at least as many vertices as edges since
mapping to destinations can only reduce the number of vertices.
For subsets mixing the two polarities add the inequalities on the
two disjoint shores. Consequently

    l ≤ 2k + 2 max |E(F)|,

where F ranges over subgraphs of J[A] in which every set of at most
b edges spans at least as many vertices. This maximum may replace
e(A) in the sufficient condition, with constants depending on b.
A graph of girth greater than b passes this local test automatically.
So on such graphs the test alone gives no improvement over counting
distinct edges. This is a limitation of this counting argument.

## Formal scope

[PivotTriples.lean](../../LinearMatroid/PivotTriples.lean) checks
the rank slack, the escape implication, destination updates,
distinctness and the triple recurrence. The common destination
invariant, construction of the questions, comparison bound and
larger-group extension are written proofs.
