# Recover the trigger order from two counts per block

[Charging average visits](PACKED_FUTURE.md) gives exact expected
O(n H log₂(2H)) comparisons for H = 1 + packing depth. The predictor
can use the maximum average number of active visits over legal trees.

Let h be the [packing depth](../cuts/PACKING_DEPTH.md#the-obstruction)
with the default base level. Put H = 1+h. On every n-element matroid
there is a **deterministic** comparison algorithm predicting a set
of the correct size with at most n/96 missed minimum-basis elements in

    O(n H log₂²(2H))

comparisons. Exact optimisation has the same **expected** comparison
bound on each input. Use public tie breaks and free structural work.
The prediction need not be independent in the matroid.

This improves the quadratic dependence on packing depth. Since
h ≤ log* n, it also gives the [general flood bound](FLOOD.md)
with all randomness deferred to repair. It gives no improvement in
the worst-case asymptotic bound as a function of n alone.

Two difficulties arise in combining those results. A packing split
can have so many small closed blocks that even listing their triggers
**in order** is too expensive. And a sorted random sample sparse
enough to afford can miss nearly all of those blocks. We recover
the order as the blocks are decoded, then grow one chain that is
inherited through the traversal.

## 1. Which trigger comes next?

Fix the actual local optimum G and direct its fundamental edges from
winners to outsiders. As in [closing components](SEAL.md), start with
isolated winners, insert outsiders in increasing order and sometimes
close and remove the component just formed. Its final outsider is
its trigger. Number closed blocks 1 through t in trigger order and
place terminal components last. Every edge goes weakly forward.
Every crossing from block i ends strictly after trigger i in weight.

Call some outsiders bad, including every trigger. For each good
outsider y the decoder knows a stamp, an integer between 0 and t.
Require only

* stamp(y) < i for y internal to closed block i,
* stamp(y) ≥ i for every edge from block i crossing to y.

Give the decoder G, the bad mask, the **unordered** trigger mask
and two integers per trigger. These integers count bad outsiders
in its block and distinct winners in its block adjacent to at least
one of those bad outsiders. They each sum to at most the node size.

Also send endpoint degrees of the following edges, called portals.
Within each closed block contract the components of the winners
and good outsiders, keeping each bad outsider separate. Take a
spanning tree of the resulting bipartite graph and remove all leaves
on the contracted side. Lift each remaining edge to an original edge.
If there were b bad outsiders, at most 2b−2 edges remain. Indeed
with g retained contracted vertices, the tree has b+g−1 edges
and at least 2g edges by the degree sum on that side. The tree
still connects all bad outsiders, including the one-vertex case.

Take the union of **all** edge sets with the specified degrees in
the full fundamental graph. Every edge in it is internal. Summing
head index minus tail index is determined by the degrees and gives
zero, and no summand is negative. This is the [degree argument](FLOOD.md#3-decode-a-block-starting-at-its-trigger).

Suppose blocks before i have been correctly removed. Work on the
remaining graph only. Open every edge to a good outsider of stamp
less than i. These edges are internal even in later blocks, since
any remaining crossing starts at index at least i. For each remaining
trigger z try this procedure, using undirected connectivity.

1. In the open edges plus the decoded union, take the bad outsiders
   reachable from z. Require their count to equal the first integer.
2. Take **all** distinct remaining winner neighbours of that set.
   Require their count to equal the second integer.
3. From these two sets expand along open edges. This is the candidate
   for z. Apply any further public block test required below.

**Lemma.** Before the further test, the true next trigger gives
exactly its block. Every passing candidate lies inside its own
block. The passing candidates are pairwise disjoint with no edges
between them.

Indeed the first set is a subset of the true bad set of z's block,
so equality of counts makes it the entire set. The second set then
contains every own-block neighbour, so equality excludes all other
neighbours. Expansion stays internal. No remaining edge can enter
a candidate from a different block, by the second test at a bad
outsider and by the stamp inequality at a good outsider reached by
expansion. There is one trigger per block. For the actual next block
all internal good edges are open, so the lifted tree guarantees the
first test succeeds. All earlier neighbours are gone, giving the
second test. Every internal edge is now open or has both ends among
the seeds. Connectivity proves the claim.

Consequently projection at G on the union of any surviving candidates
is a direct sum of their individual projections, by the
[induced graph identity](SEAL.md#1-describe-the-hidden-partition).
We may encode the actual choice using the simultaneous packing
restriction on these projections. This works even though some
other candidates may be proper subsets of their blocks.

## 2. Two splits at each packing level

Use the [original levels](../cuts/PACKING_DEPTH.md#the-obstruction) unchanged.
Level j members have size at least 2048·2^j. At allowance j+1 on
a connected input outside level j+1, use its witnessing removals
and partition and the [local cut predictor](../cuts/LOCAL_CUT.md). Thus
q removals and connectivity K cost q+K ≤ m/(2048·2^j) misses on
m labels. Each resulting minor, possibly in reversed duality, has
no direct-sum minor of level-j members U with

    Σ_U 2^(−|U|) > 1.

Set d = 2^j. Make the following two successive ordered splits.
In either split close exactly when the projection of the newly
formed component satisfies the specified test. Test projections
of candidates by that same predicate in §1.

* **First split.** Test for a direct-sum minor of d level-j members.
  Each passing candidate A has such a summand of size ≤ |A|/d.
  These smallest summands can be realised simultaneously by the
  lemma. Therefore Σ_A 2^(−⌈|A|/d⌉) ≤ 1. A prefix code can name
  the next candidate in ⌈|A|/d⌉ bits. Only the actual next choice
  is paid for, so the sum is at most m/d plus the trigger count.
* **Second split.** After omitting the first triggers, each resulting
  component has no direct-sum minor of d level-j members. Here test
  for being at level j itself. Fewer than d candidates pass, since
  d of them would give the forbidden minor. Use j bits per choice.
  For j=0 no such choice is needed.

In both splits, terminal components and components after deleting
the trigger fail the test, by the state just before closure and
composition of projections. This requires no hereditary property
of level j. As in [SEAL §4](SEAL.md#4-choose-a-partition-we-can-actually-use)
the public algorithm chooses a feasible ordered partition, reference
basis and smallest possible crossing cover after probing. Require
the closed-block test, the above failure tests on the resulting
components, forward crossings and certification outside the cover.
The witness for feasibility is the true split. The chosen one can
differ. Predict the chosen triggers lose and pass to those ordinary
components. After the second split recurse with allowance j.
Separate disconnected inputs for free. At allowance zero use greedy
after sorting components of size below 2048.

Across a prediction on n labels, the sum V of ordered split sizes
is ≤ 2hn. At each j either split has total size ≤ n and at most
n/(2048·2^j) triggers. Thus both the total order code and total
trigger count are O(n), by summing (j+1)/2^j. This holds separately
for true and chosen plans. Write Z for total q+K and chosen skips.
Then Z ≤ 3n/1024 by summing the three geometric allowances.

## 3. Get stamps without sampling

Use one sorted chain per current problem. Start empty. At a split
retain the chain across passes. At descent restrict it to each child,
reversing in a dual call. Thus each original label can be inserted
at most once in the **entire prediction**. Only actual comparisons
or inherited order place labels in this chain.

A record supplies t abstract cuts, one just after each true trigger.
The decoder needs their order relative to the chain before it knows
the permutation of the trigger IDs. Give the counts of cuts in the
chain gaps. A cut is in gap j if exactly j chain members are at or
before its trigger. Hence the stamp of a good outsider is available
before §1. Use the number of cuts strictly before its last certified
chain lower bound, or zero without a bound. For a chain outsider
use itself as the bound. These stamps never overstate the number
of triggers strictly cheaper than the outsider.

After decoding the hidden blocks, forecast one cut per label.

* A closed winner uses its own trigger.
* An outsider uses the last trigger of a block crossing into it.
* Use blanks for missing forecasts.

Run the [price insertion search](../prices/PRICE_CHAIN.md#1-insert-only-at-forecast-slots)
on nonchain labels with these forecast gaps. In detail, for integers
B,c mark slots by sweeping the forecast mass through the gaps,
marking and resetting whenever the accumulated mass exceeds
2^(−B−c) times the current population. Ignore blanks. Binary search
for the true gap among the marks, inserting on an exact hit.
On a miss add 2^B copies per record forecasting a gap in the same
unmarked run as the true gap. Growth is at most 1+2^(−c).
If the true record's forecast gap equalled the actual gap and
insertion failed, count the label as exceptional. It earned the
reward. Otherwise a nonblank omitted label is separated from its
cut by a chain label, permanently.

For each insertion split the cut count of that gap between its two
children. The update can be sent **online** by one direction bit and
a self-delimiting integer for the smaller part. If the parts are a,b,

    (1+min(a,b))(1+a+b) ≤ 2(1+a)(1+b).

Summing logs telescopes over the gap forest. Final log potentials
sum to at most t. Thus the extra code costs O(t + insertions),
even for an adaptive insertion order. The algorithm branches on all
splits with their code masses. There is no need to send anchor ranks.

At pass end, for each omitted label forecast just one chain comparison.
For a winner use the last member at or before its cut, for an outsider
the first strictly after its cut. Skip blanks and missing neighbours.
Run B+c weighted median probes per row and add 2^B copies for surviving
forecasts as in [FLOOD §4](FLOOD.md#4-algorithm-and-charges). Again
growth is at most 1+2^(−c). Count unresolved true comparisons as
exceptional too, counting the union of the two kinds once.

Every nonexceptional closed winner is certified at or before its
cut's left neighbour, meaning the last chain label on that side.
Every nonexceptional outsider with a forecast is certified at or
after the first chain member beyond its cut. For omitted labels
the insertion separation ensures that neighbour exists and the test
has this direction. For retained labels use their own chain position.
Hence each crossing with both endpoints nonexceptional is certified,
and nonexceptional outsiders have the stamps required in §1.
For the next pass mark triggers and exceptional outsiders bad.
In pass one mark all outsiders bad. Terminal outsiders are included
in this rule, but need no internal tree.

## 4. Accounting

Set c = ⌈log₂(16H)⌉, p = 2^(−c), and use k=c+12 passes with
B a sufficiently large absolute constant times c. Keep a separate
population per pass number across the traversal. At each split its
decoder uses the chain and comparisons already available there,
including those of earlier passes. Recompute stamps with the current
chain. Use the public candidates to choose children after all passes.
All populations follow those children, retaining masks for pending
siblings. False or malformed branches can be dropped. These finite
operations on hypothetical records cost no weight comparisons.

Write R_i for total exceptional labels in pass i, R_0=V. The chosen
covers sum to at most R_k. The [improving cut](../exchanges/IMPROVING_CUTS.md)
and local cut estimates give at most R_k+Z missed winners. The number
J of flips in the true basis masks at transitions is at most
2(R_k+Z). Indeed compare the true parent with the rank-sized output
using exact child answers at that transition. Its Hamming error is
at most twice the local miss allowance. Restrict to surviving child
labels and complement where necessary. Removed labels and padding
need no flips. This argument applies separately at each transition.

For clarity the entire log cost for one population tracking the
true branch is at most

    C c (n + J + R_{i−1})

for an absolute C. Here are the charges.

* Start with n bits. Charge flips, trigger masks and bad masks
  with Bernoulli mass p for each one. Each zero costs ≤ 2p bits.
  The sum of bad counts is at most R_{i−1} plus all true triggers.
* For each portal endpoint degree and each initial gap cut count
  use mass (1−p)p^a at count a. Total degree is at most four
  times the bad count. Gap counts sum to the trigger count.
  The number of coordinates for all these zero charges and mask
  defaults is O(V+n), including the local cuts. Thus they cost O(n).
* For the two integers per trigger use mass p(1−p)^a. Each costs
  c+2pa bits at most. Their sums per split are at most twice its
  size. Order choices and online cut splits add O(n) by §§2–3.
* Population growth adds at most 4pV bits. All geometric codes
  can be truncated at the largest legal value, dropping unused mass.

Each exceptional label earns at least B bits. Take B ≥ 65536 C c.
Then 65536 R_i ≤ n + J + R_{i−1}. Since 16384 V ≤ 2^k n,
the [pass recurrence](../../LinearMatroid/Flood.lean) gives
32766 R_k ≤ 18n + 5Z, enough for R_k+Z ≤ n/96.
All searches cost O(c) comparisons per label per pass. This proves
the deterministic prediction bound. Apply [fresh repair](../repair/PREDICT.md)
with the same depth ceiling on every minor and dual to obtain the
claimed exact expected cost.

## Checks and scope

[Lean](../../LinearMatroid/PortalFlood.lean) checks the two count tests,
internal growth, coverage given the seed condition, exclusion of
incoming edges, the pruned size and split inequalities and final
recurrence accounting. [Flood](../../LinearMatroid/Flood.lean) supplies
the degree-union identity. The tree construction, matroid reductions,
codes and comparison algorithm composition remain written proofs.

[The graph test](../../scripts/check_portal_flood.py) checks the decoder from
endpoint degrees on 5,000 generated ordered graphs. It includes
later candidates passing both counts and cases where the degree
union strictly enlarges the transmitted edges. It tests the lemma,
not the asymptotic comparison bound.
