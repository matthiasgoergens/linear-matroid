# One price for many nearby quotas

[Batched local orders](RUN_BATCH.md) also work without bounded individual runs and give linear comparisons for linear total edits at fixed depth.

[Packing depth](RUN_PACKING.md) now gives expected linear comparisons for the fixed-run case. The local exchange lemma below also applies to arbitrary groups without a bound on changes inside the group.

Take any matroid given by upper quotas on sets of labels. Order the
rows so that each label occurs in at most d runs, for fixed d. No
bound on the number of rows or on their sizes is needed. The row
order has nothing to do with the unknown weights. One run means that
each label occupies an interval of rows. The assumption that the
quotas define a matroid matters.

**Result.** Put H(n) = 1 + log* n, L(n) = ⌈H(n) log₂(2H(n))⌉ and
B(n) = L(n)². Let a(n) count iterations of B down to a sufficiently
large fixed cutoff. For some constant C depending only on d, exact
minimum basis selection takes expected

    O_d(n C^a(n))

weight comparisons on every input. In particular a single reduction
gives O_d(n L(B(n))) and we can repeat it any fixed number of times.
The fully iterated factor is unbounded but smaller asymptotically
than any fixed positive number of iterates of L. Indeed B(x) ≤ √x
above the cutoff, so a(x) = O(log log x), and applying that bound
after one more iteration gives C^a(x) = o(L(x)). Apply it after
any fixed number of initial iterations, using L(x²) = Θ(L(x)).
Here and below unweighted work can be exponential. Use public ties.

The [earlier run bound](RUN_PRICES.md) charged for every row. We
group consecutive rows, paying for one small matroid problem on the
labels that change in the group. The key is that this solve reveals
comparisons between global winners and losers even when it gets their
other global memberships wrong.

## An exchange lemma for an arbitrary matroid

Let G be the global greedy basis. Fix I ⊆ J and find the greedy
basis W of (M restricted to J)/I. Define

    C = (G ∩ J) − W.

Only W is computed. Call F tight if |G ∩ F| = r(F). Whenever
I ⊆ F ⊆ J is tight, the same C works for all such F.

1. C ⊆ F and |C| = r(I).
2. If y in F−G is dearer than all of G ∩ F then y is outside W.
3. For **any** y in F−G outside W, every global exchange b → y
   with b dearer than all of C is a local exchange in W. Here
   b → y means replacing winner b by loser y gives a basis.

For (1), greedy restricted to J takes both G ∩ J and W, by
diminishing returns. Thus C and W together are independent and
|C| ≤ r(I). At most r(F)−r(I) members of W are in F, so tightness
forces at least r(I) members of C in F. In particular C ∪ W is
a basis of J. For (2), y is spanned by the cheaper winners of F.
It loses even on restriction to J, so cannot be in W.

For (3), tightness forces b into F. Since b is later than C it
belongs to W. Let D = W−b. Every member of C is spanned by I ∪ D.
Indeed it is either in I or was locally rejected before b arrived.
The fundamental circuit of y in G lies in (G ∩ F) ∪ {y} and contains b.
Thus D, C and y together span b. Consequently I ∪ D ∪ {y} spans b
and has rank r(J), proving the local exchange. This also rules out
y in I in this case.

Every local exchange comparison is certified by the local solve.
Otherwise some linear extension of its comparison transcript would
make that exchange improving while the algorithm returned W.
This argument uses always correct comparison trees, with coins fixed.

## From a group of rows to one cutoff

For a group take I to be the intersection and J the union. Call
J−I its boundary. Use the exchange lemma once. In hindsight give
the group the last weight in C as cutoff (bottom for empty C) if
some row is tight, and infinity otherwise. Use actual ranks for
all quotas, which preserves the matroid.

Every global loser y has a tight row containing y whose winners
are all cheaper. Some quota is violated by its fundamental circuit,
and minimality puts the entire circuit in that row with quota one
less than its size. Choose one such witness. Its group has cutoff
below y by (1). Call an exchange live if it is not already certified
by the local comparisons.

* If y belongs to the boundary of its witness group, assign it to
  that group's boundary. By (2) and (3) every live source into y
  is at or below the group's cutoff.
* Otherwise y belongs to the intersection of its witness group.
  Assign it to the **least cutoff** among *all* groups whose
  intersections contain y, breaking ties by group index. Its new
  cutoff is still below y. The new group has some tight row and
  y belongs to that row. Since y is in I it is outside W, and (3)
  again bounds all live sources by the new cutoff.

Thus every live source into a target is cheaper than **every**
target assigned to that same group. The algorithm needs no values
of these cutoffs. This is stronger than the
[prefix guarantee for the compiled row](../heaps/SPARSE_QUOTAS.md#compiling-overlapping-matroid-minors),
which alone need not certify exchanges.

## Making the groups and predicting

On v live labels use L = L(v), B = L². Above a fixed cutoff assume
B < v. Restrict the row order to the minor. Contraction fixes a
basis of the contracted labels and subtracts its row occupancies,
then one intersects the rows with the remaining ground set. Thus
every minor retains the run bound, including the local minors.

Greedily extend each group while the sum of symmetric differences
of consecutive rows **inside** it stays at most B. The total path
length is at most 2dv. Each finished group except the last, charged
also its outgoing edge, costs more than B. Hence there are
f ≤ 1 + 2dv/B groups. Each boundary has size at most B and each
label occurs on at most 2d boundaries, since each needs a distinct
membership change. Solve all the local minors, of total size ≤ 2dv.

Here are details of how to use the [local price predictor](LOCAL_PRICES.md#finding-witnesses).
It needs a menu with at most 2^O_d(v) records. Each record partitions
its targets into at most O_d(v/L) groups of peers, called fibres.
The possible peers of any label across the menu must lie in a public
list of size 2^O_d(L). Only one record need have the live-source
property above. We can give such a menu.

* For boundary targets send the chosen boundary per target, at most
  2d choices, and use a fibre per boundary. Possible peers are in
  the union of those boundaries.
* For intersection targets the f intersections still have at most
  d runs per label. Two separated runs require an intervening
  group missing the label in at least one row. Send target masks
  and the histogram of assigned group indices. This determines
  the least-cutoff assignment by enumerating strict priority orders.
  Any different assignment increases the sum of true priority
  positions, impossible with the histogram fixed.
* Apply the [four lists per run](RUN_PRICES.md#four-public-lists-per-run)
  with chunk size B to those intersections. Choose one of four
  chunks for each target's run containing its assigned group. The
  number of occupied (group, chunk) pairs can be made at most

      O(f + (dv+f)(1 + log₂ B + log* (dv+f+2))/B) = O_d(v/L).

  Use those pairs as fibres. Send the two choice bits per target.
  All possible peers are among at most 4d public chunks of size B.

Discard records exceeding the budget. There are O_d(v) bits in
total, including the histogram by stars and bars. The public peer
lists have size O_d(B). For any fixed ε > 0 the predictor now costs
expected O_{d,ε}(v) additional comparisons for a basis missing at
most εv winners in expectation. Briefly, sample about Kv/L labels,
sort sampled peers in batches, and probe each target against the
first sampled peer in its proposed fibre using the sorted row lemma.
The expected loss up to and including the first sample is at most
(v+1)/(sample size+1) per true fibre. Take K large and use exact
keys if the sample is full. The record bound controls unresolved
probes. Propagating lower keys through known comparisons preserves
certified arrows, and all other true arrows into resolved targets
are protected by the common cutoff except for the sample losses.
The inversion matching and grouped prediction finish exactly as in
the linked proof. Only the local solves precede these fresh coins.

## Recursing at two sizes

Use [square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
on this basis, say with both rates 1/8 and ε = 1/256. At most 2εv
wrong bits in expectation give expected total repair child volume
at most (1/4 + 14·2ε)v < v/2. The other cost is expected O_d(v).
Use fresh coins at every call.

Fix a ceiling n and consider just the tree of repair calls, treating
local solves as subroutines. Its expected total volume is at most
2n by geometric summation, and all its local subroutines have size
at most B(n). For a uniform cost per label T(n) over sizes up to n
we may therefore use

    T(n) ≤ O_d(1) + 4d T(B(n)).

Here bounded sizes use sorting. The inequality can be read as
defining an upper bound by induction on the ceiling. The repair
tree terminates almost surely by its volume bound even if a child
occasionally has its parent's size. This proves the result. Stopping
after one reduction and invoking [future trees](../general/FUTURE_TREES.md)
gives the simpler single-step bound. If all local problems throughout
repair have a uniform linear solver, the same calculation gives linear
comparisons outright.

## A more general sufficient condition for linearity

In every v-label minor above a fixed size, allow a fresh unweighted
grouping of any valid quota presentation. It suffices that

* there are O(v/L(v)) groups and the ordered intersections have
  O(1) runs per label,
* each boundary has size at most 2^O(L(v)), each label is on O(1)
  boundaries, and
* the boundary minors together admit expected O(v) comparisons.

Then the whole problem takes expected O(n) comparisons. The same
chunk calculation applies and the repair volume is geometric.
The intervals may be specified by any I,J bracketing the group's
rows. The exchange proof uses only containment. There need be no
bound on the number of changes **inside** a group. For example,
each local solver can be a [laminar selection](../heaps/DIRECT.md)
even if no common laminar family is available for the global solve.
Finding such a grouping for unrestricted matroids remains open.

## Checks and remaining cost

[Lean](../../LinearMatroid/IntervalPrices.lean) proves the common-count
argument and the exchange and rejection implications from their rank
hypotheses. The [finite checker](../../scripts/check_interval_prices.py)
tests all intervals and tight intermediate sets on all four-label
matroids up to order relabelling, plus three larger examples. The
menu construction and comparison recurrence are written proofs.

The factor 4d counts local volume across the repair tree. Even one
run permits the two ends of an interval to appear in different local
solves. Can we reuse comparisons between these calls or charge each
label only until it has supplied enough local exchange information?
The construction also leaves open how to handle unbounded runs.
