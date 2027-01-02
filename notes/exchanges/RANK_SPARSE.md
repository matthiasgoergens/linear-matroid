# Sparse prefix search by rank alone

[Screening by grounding class](../graphic/CELL_SCREEN.md) combines local four-endpoint queries to recover supports of unbounded size.

[Pooling row loads](../graphic/POOLED_ROWS.md) uses these supports to predict the optimum without a prefix assumption on the new order.

Take two bases A and O of rank r. The dates A have a hidden strict
order. At each cut contract the suffix of A. Assume the nonloop
parallel classes of O have independent representatives at every cut.
This is the same hypothesis as in [rank pair search](RANK_PAIR.md).

**For any fixed k, given q targets, expected O(r+q) date comparisons
suffice to find for each target the longest prefix on which it is
spanned by at most k endpoints from O.** The matroid is arbitrary.
There is no need for field operations. Rank queries and all other
work are free. The order may be adversarial.

Two ideas make the [field algorithm](SPARSE_ROUTE.md) unnecessary
here. At the first cut requiring k terms we learn k distinct
classes. We can test a proposed placement using one set of pivot
dates per target, even though we cannot afford to test membership
in all these classes directly. Second, the table tree gives a
deterministic sample with **singleton** missing classes. This
lets us launch speculative searches with no correctness promise
on some of their inputs.

## Anchors and pivots

Write N(L) for contraction of A outside L. Use parallel copies to
distinguish dates, endpoints and targets. Include a dummy loop as
a vertex. Cells of a prefix are parallel classes in N(prefix),
including one cell for all loops. Each date splits exactly one cell
in two. Use the [symbol table](RANK_PAIR.md#setup-and-two-primitives)
and tree from that note. Agreement through a prefix is cell equality.
The two ends of the tree edge labelled i witness the split at i.

Solve budgets h = 1,...,k, starting with the empty tuple. For each
target x find the first failure J of its previous solution by the
[forced basis calculation](DEADLINE_PROBE.md#three-batches-of-minima).
Keep exact answers. At J the unique support on nonloop cells has
at least h members by optimality for h−1. It lies among the old
tuple and the two witnesses at J. Indeed the date itself is spanned
by those witnesses in N(prefix through J), since contracting it
merges their cells. Adding it to the old tuple spans x.

Test all h-subsets of that pool through J by batched forced bases.
If none succeeds the old solution stays optimal. Otherwise choose a
successful tuple a of **anchors**. Its entries occupy exactly the h
necessary cells. Henceforth each slot must agree with its anchor
through J. Call such a tuple valid. Every answer through J can be
put in valid slot order.

Force a into A, dropping the earliest available circuit date at
each insertion. Let D be the h dropped dates. Equivalently D is
the set of dates where the rank of the anchors increases as the
prefix grows. Indeed the forced basis greedily keeps dates from
last to first, skipping a date exactly when contracting it reduces
anchor rank relative to the later suffix. All of D is through J.
It includes the birth of every anchor, since a new nonloop cell
previously at the root increases anchor rank.

The anchors are a basis in N(D), and x needs all of them there.
To see the latter assertion, in the forced basis the support of x
uses no date later than J. Contracting the other retained basis
dates preserves exactly its anchor support, which must be full
since no smaller tuple works through J.

## Two tests without asking whether a date precedes J

Give slot b the colour of its anchor in N(D). A proposed endpoint
has that colour if it is a **nonloop** parallel to the anchor there.
All valid tuples have the right colours. For any correctly coloured
tuple t form the basis

    (A − D) ∪ t

and let H(t) be the dates in the fundamental support of x on this
basis. These are free rank tests. Through any cut P,

    H(t) misses P    iff    t spans x in N(D ∪ P).

Indeed the dates contracted are exactly the nonpivot basis dates
outside P. At and after J this is the ordinary prefix test.

**Lifting agreement.** For any prefix P through or before J, if
a vertex has the right colour and agrees with its anchor on P,
they are parallel in N(D ∪ P).

Work in that last matroid. Put E = P − D and F = D − P. These are
disjoint subsets of a basis. The two vertices agree after contracting
E and after contracting F. Write a for the anchor. Either a is a
loop after contracting F, or it remains a nonloop after contracting
both, since its birth belongs to D. In either case E and F have
additive ranks even over a. In the loop case a is spanned by F
and independent of E. In the other case it is independent of their
union. Thus the closures of E+a and F+a intersect exactly in the
closure of a, by submodularity. This proves the assertion.

**Tournament.** Compare tuples s,t at the first date i where any
aligned slots differ. If identical keep either. The rule only
needs to preserve an optimal valid tuple whenever one is present.

* If several slots differ at i, prefer the tuple matching the
  anchor symbols there in all those slots, breaking ties arbitrarily.
* Otherwise prefer t if it has all the right colours and i is
  outside H(t). Prefer s in every other case.

Suppose at least one tuple is valid. If i is after J, both are
valid. Only one slot can differ because only one cell splits and
the slots were already distinct at J. If one answer is strictly
better, the worse first fails at i. Indeed before i they agree,
and if both pass i they must use the same cells there, since
each of the h old cells still requires a descendant. So the
mask test chooses correctly.

For i through J the valid tuple matches all anchor symbols and
the other tuple is invalid. Only the single differing slot needs
explanation. If the challenger t is valid it passes the test.
Suppose s is valid and t has the right colours. Work in N(D ∪ P)
with P ending at i. By lifting, s agrees with the anchors here,
as do all unchanged slots of t. The differing slot is genuinely
different here, since contracting back to P distinguishes it.
Yet with the strict prefix before i both tuples lift to the same
anchors. In particular i cannot belong to D.

The changed endpoint lies on the line through i and its old anchor,
since contracting i makes them parallel nonloops. It is not parallel
to the anchor. The anchors together with i are independent since
contracting i preserves their independence. Hence replacing that
essential anchor by the new point loses x. Indeed if x were still
spanned, exchange would recover the old anchor and then i from
the new tuple, which would span h+1 independent elements. Thus
i belongs to H(t). This proves the tournament rule without ever
comparing i with J.

## A sample that cannot leave a large hole

A recursive job fixes some slots to specific vertices and allows
the remaining slots to range over a common set U. It must return
a best valid completion **if one exists**. Otherwise any completion
respecting the fixed slots is allowed. In particular we never need
to discover that a speculative call is infeasible.

Build the [table tree](../projections/TABLE_ROUTE.md) on U. Its
edge dates R include the first difference of every two vertices
of U. They suffice for comparisons in this call. In child calls
build the tree on just these columns. This preserves all pair
differences, including the prefix partitions on the child set.
Every cell restricted to U is connected in the tree.

Take the smaller side S of a bipartition of this tree. Every
connected subset disjoint from S is a singleton. Stop at one
vertex or no free slots. Otherwise solve recursively with free
slots restricted to S. Keep that answer t as a candidate.

Launch the following trials, each fixing one more free slot and
allowing all other free slots to range over U again.

1. For each free slot find a closest vertex of U to its anchor.
   If outside S try fixing that slot to it. Searching on R alone
   suffices. A strictly better match first beats a worse one at
   their first difference, which lies in R.
2. If t has the right colours, find the earliest member of
   H(t) ∩ R. If it exists, try each end of its tree edge outside
   S in each free slot.

Batch these jobs into one smaller-budget call. Compare all returned
tuples and the incumbent by the tournament above. The first aligned
differences needed by the tournament lie in R since fixed slots
are identical. All pair tests can be prepared together.

**Why a trial suffices.** Suppose a valid completion on U exists.
If S has none, some free slot's required cell at J misses S.
Its intersection with U is a singleton. The closest vertex trial
fixes exactly that compulsory slot.

Otherwise t is valid and optimal on S. Suppose it can be improved
on U. At its first failure i the better tuple agrees in each slot
through i−1, since both pass there and all h slots are necessary.
At i one free slot changes, so i belongs to R and the mask lookup
finds it. The improving child must miss S, since a representative
in S would let us replace that slot of t and pass i. Again the
missing child is a singleton in U. It is one end of the edge at i
and compulsory for every optimum. These arguments prove correctness
by induction. They also explain why an arbitrary output from an
infeasible call is harmless.

## Costs and consequences

For l vertices, Q jobs and fixed k, construction and all local
batches cost expected O_k(l + √(lQ)) comparisons. Use the shared
extrema bound on O(l) keys with O_k(Q) sets. For nearest searches
the [same estimate](../projections/TABLE_ROUTE.md#searching-with-only-the-departure-labels)
sums geometrically down the search structure. Building the smaller
tree can use the parent columns, charging that construction to
the parent. Each job sends at most 3k trials to the lower-budget
call. Induct on the number of free slots and sum over the chain of
halvings for the same budget. This gives O_k(r + √(rq)) overall
for positive r, including finding the anchors. No total-work
claim is intended.

One can also get polynomial dependence on k. With b free slots
remove at most l/(b+1)² vertices leaving components of size less
than (b+1)². Root the tree and remove a vertex when its remaining
subtree reaches that size, charging the disjoint removed subtree.
If the sample is empty use one vertex and stop the sample recursion
there. In both trial rules try the whole remaining component of
each proposed nonsampled vertex. It contains the entire missing
cell. The number of trials is O((b+1)³) per job. The
[geometric product calculation](SPARSE_ROUTE.md#comparison-bill-for-variable-k)
then gives the same bound as over fields for the searches.
The h-subsets for initialisation come from at most h+1 vertices,
so the h insertion batches per budget also fit that bound.

In particular on **any matroid** after the two-endpoint deadline
solve we can find the first cut requiring more than k coordinates
for every target, for any fixed k. Comparing actual prices
with the failure dates for budgets zero through k gives the
residual support sizes capped at k+1. When the size is at most k,
the first successful budget supplies representatives. A new order using larger explanations need not
maintain independent parallel classes. The obstacle to iterating
the procedure remains.

## Checks

[Lean](../../LinearMatroid/RankSparse.lean) proves the modular
intersection and lifting lemmas. The tournament, recursion and
comparison bound are written proofs. The [prototype](../../scripts/rank_sparse.py)
uses the smaller bipartition side and batch extrema oracles.
The [checker](../../scripts/check_rank_sparse.py) scores placements
against all endpoint subsets at each tested budget. It passed
100 Vámos extensions and 100 instances each over GF(2), GF(3)
and GF(7), testing budgets one through min(5, rank).
