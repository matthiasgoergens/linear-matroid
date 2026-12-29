# Deterministic prediction when one key has many copies

[Aggregating wins across the public tree](../general/GROUP_FUTURE.md) gives
deterministic prediction in O(m H log₂(2HM)) comparisons for m keys of
multiplicity at most M, H = 1 + log* m. This reduces the denominator
in the sufficient batch-gain condition to H log₂(2H) for H = 1 + log* n.

Suppose several matroids use overlapping lists of the same keys.
One comparison orders two keys everywhere. Take the direct sum on
occurrences and fix public ties within each key. For m keys with
at most M occurrences each, put H = 1 + log* m.

**Theorem.** A deterministic algorithm predicts a set of the right
size with at most Mm/512 wrong occurrence bits in

    O(m H log₂(2H) log₂(2HM))

key comparisons on every input. Structural work is free. The set can
be dependent. The same bound holds with H = 1 + grouped packing depth
defined below. Any smaller fixed error fraction is possible with
changed constants and a larger base cutoff.

For V occurrences, split each key in public tie order into consecutive
pieces of size at most M = ⌈V/m⌉. This gives at most 2m keys and
at most 4V in the error denominator. Thus for any fixed ε > 0 we get
**εV errors deterministically** in

    O_ε(m H log₂(2H) log₂(2HV/m))

comparisons with H = 1 + log* m. In particular the prediction is
linear in V once V/m ≥ H log₂²(2H). This removes sampling from
[changing the basis](../general/KEY_FLOOD.md) and allows arbitrary multiplicity.
It does not derandomise [exact repair](../repair/PREDICT.md).

There are two obstacles. A group can be both head and tail, even in
a single block. And the reference basis changes every pass, so a
test about the true optimum cannot simply be reused. We keep two
chain witnesses per resolved group and check every good vertex of
a candidate, including the predecessors used to start the search.

## 1. Grouped packing

Use [packing depth](PACKING_DEPTH.md#the-obstruction) with the
following conventions. Sizes count groups. A minor removes whole
groups, fixing any mixture of contractions and deletions **within**
each removed group. Direct sums separate whole groups. Connected
means there is no nontrivial such separation. Equivalently identify
equal keys in any fundamental graph and test connectivity. A cut
has no fundamental edges across it iff both sides are saturated.
In the level definition use cutoff 32768 and charge q removed groups
and K/M for the maximum connectivity of a union of parts, measured
in occurrence rank. M is fixed throughout. Take h least such that
no such minor is at level h. The same size induction gives h ≤ log* m.

Here is the traversal, recalling [the two splits](../general/PORTAL_FLOOD.md#2-two-splits-at-each-packing-level).
Separate components. At allowance zero sort the bounded components.
At allowance j+1 the input fails level j+1. Use witnessing removals
and the [local cut](LOCAL_CUT.md) on its partition. This costs at most
Mq + K missed winners, including forcing removed bits, with

    q + K/M ≤ u/(32768·2^j)

on u groups. The local minors respect groups, also in reversed dual
order. Each has no packing of level j. Keep all predictions rank
sized, padding as in the local cut proof.

Within each such minor make two ordered splits, d = 2^j.

1. Close when the component projection contains a direct-sum minor
   of d level-j members.
2. On each surviving component close when its projection is at level j.

Recurse at allowance j. In a split use the true greedy basis for
analysis. Draw feasible exchanges winner to loser on occurrences,
identify groups and drop loops. Insert groups in real priority order,
closing and removing the newly formed component whenever the test
passes. The last inserted group is its trigger. Projection contracts
the reference winners outside the part and deletes the other outside
occurrences. This induces the internal exchange graph. Crossings go
forward and their heads are strictly later than the source block's
trigger. The terminal components and the components after projecting
away each trigger fail the test by the state before closure. Neither
test needs to be hereditary.

## 2. Keep the plan while changing the reference

In a split keep a sorted chain of groups. It only grows. A chain key
uses itself as both witnesses. For other keys retain the strongest
known chain lower and upper witnesses, allowing exterior sentinels.
Cut i is immediately **before** trigger i in true order. Its gap is
the number of chain members strictly before that trigger.

Initially all keys are bad. Triggers stay bad. Require the following
at each pass.

* A good member of closed block i has an upper witness strictly before
  its trigger.
* All crossings go forward. For each crossing out of i a good head
  has a lower witness at or after the trigger, and a bad head is
  truly later than the trigger.

At the beginning of each pass replace the reference by greedy with bad groups in real order and
good groups placed immediately after their lower witness, before
nonchain bad groups in that gap. A good chain member comes first
at its own position, otherwise break good ties publicly. The good
suborder is public given the mask. In particular a good group
precedes trigger i iff its lower index (zero if missing) is at most
the gap of cut i, even when the trigger itself is on the chain.

At the start the reference is the true optimum. Keeping the same good
groups while refining the chain preserves the witness inequalities.
The [slack argument](../general/KEY_FLOOD.md#why-the-plan-survives) now applies.
In the contraction of earlier blocks, the new prefix through the
trigger consists of the entire block A and some C. No old arc goes
from A to C, and none enters A. Old slack f is zero on A and on the
set D consisting of C and all old winners outside A, by fundamental
circuits. Submodularity gives f(C) ≤ f(A∪C). The change in slack is
modular, so new slack on A plus that on C is at most new slack on
the prefix, zero. Thus both are saturated. This proves the crossing
invariant inductively for the new graph.

The block projections themselves are unchanged. Each is equivalently
obtained by contracting earlier blocks and deleting later ones,
since block prefixes are saturated. Inside a block the trigger is
last in both orders, so projecting it away just restricts to the
rest. The terminal contraction is unchanged too. Thus the packing
tests survive, even if individual arcs change.

## 3. Recover the next trigger

A hypothetical record sends the bad mask and win counts on bad
groups. This identifies the new basis by minimising the remaining
public cost as in [the count decoder](../general/KEY_FLOOD.md#describe-only-bad-keys).
For clarity, assign spaced integer prices to the public good order,
leaving room to interleave all bad groups. Use a multiplier larger
than the total tie cost. The unknown primary contributions of bad
groups are constant with the specified counts. The resulting minimum
is unique by distinct individual costs in the full greedy order.
The record also sends the trigger mask and the histogram of cuts in chain
gaps. Before knowing trigger order we can therefore recognise good
groups whose lower index is at most the gap of cut i. Call them early.

For each trigger send two integers, the number of bad groups in its
block and the number of distinct internal predecessors of those bad
groups. Predecessors can be bad too. Each column sums to at most u.

Within each closed block contract the undirected components of all
arcs with good head. Mark the components containing any bad group.
Take a tree connecting the marked components and prune unmarked
leaves. With b bad groups at most 2b−2 edges remain, since every
unmarked vertex has degree at least two. Lift these edges and send
their total in- and outdegrees per group. Use the union of all arc
sets with those degrees. Every such arc is internal by summing the
block-index differences, all nonnegative with sum zero.

After removing blocks before i, open all arcs with early good head.
These are internal, since a crossing from a remaining block would
require a lower witness at or after trigger i. Try each remaining
trigger as follows, using undirected reachability.

1. Reach bad groups via open arcs and the decoded union. Check the
   first count. This subset of the true block's bad groups must then
   be the whole set.
2. Take all remaining predecessors of that set. Check the second
   count. These include all internal predecessors, hence no others.
3. Expand from both sets along open arcs. **Require every good group
   reached, including seeds, to be early.** Apply the split test
   to the candidate projection.

Every passing candidate stays in its own block and contains all its
remaining predecessors. At a bad head this follows from step 2.
At a good head it follows from step 3 because the arc is open.
For the actual next block all internal good-head arcs are open,
so the lifted tree connects its bad groups. No outside predecessors
remain. Every internal edge is open or has both ends seeded, so we
get the entire connected block. This proves completeness.

Passing candidates are disjoint with no edges between them. Their
projections coexist in a direct-sum minor. In split 1 take a smallest
level-j summand from each candidate A. Absence of a packing gives
Σ_A 2^(−⌈|A|/d⌉) ≤ 1. Use those lengths for a prefix code identifying
the true choice. In split 2 fewer than d candidates pass, by failure
of the first test, so j bits suffice. For j = 0 there is no second
closure. This recovers the order without listing a permutation.

## 4. Buy both witnesses with one insertion

For each bad nontrigger forecast the cut of its own closed block
if any and the latest cut of a block crossing into it if any.
These are an upper and a lower test respectively. Use one chain
for both, inheriting its restriction in each child, reversing on
duality. A group is inserted at most once in the entire traversal.

Here are details adapting [chain probing](../general/PORTAL_FLOOD.md#3-get-stamps-without-sampling).
Use one population of hypothetical messages per pass number across
the traversal. For parameters b,c let p = 2^(−c). On each nonchain
group sweep the gaps with the **combined** mass of both forecasts,
at most twice total population mass. Mark and reset whenever the
accumulation exceeds 2^(−b−c) times population mass. Binary search
the marks and insert on a hit. On a miss multiply by 1+2^b each
record forecasting either gap in the same unmarked run as the true
gap. Growth is at most 1+p. If either true forecast coincided with
the actual gap on a miss, the true record earned this reward.

Each insertion splits the cuts in its gap. Send the smaller count
self-delimited and one direction bit, branching the population with
the corresponding prefix masses. The cost is O(t + insertions)
for t cuts by the telescoping split inequality in the linked proof.
A trigger inserted now has its cut on the left.

At pass end forecast for omitted groups the last chain key strictly
before the own trigger and the first at or after the incoming trigger,
where required. For each of the two rows use b+c weighted median
probes and the same reward on unresolved forecasts, with growth at
most 1+p. Missing neighbours give blanks. Outside rewarded misses
of the true record the needed neighbours exist and have the right
direction. Indeed at insertion a nontrigger before its own trigger
has actual gap at most the cut gap. Unequal gaps put a chain key
between them. For the incoming test the inequality reverses. Later
insertions preserve these witnesses. Inserted keys use themselves.

Promote bad nontriggers with both required witnesses to good. The
invariant holds at the current basis. At the end all good-to-good
crossings are certified in true order through their chain witnesses.
The actual algorithm enumerates reference bases and partitions
meeting the forward, size, trigger and child failure conditions,
minimising the group cover of uncertified crossings. The last
reference witnesses feasibility. By [improving cuts](../exchanges/IMPROVING_CUTS.md)
each covered group costs at most M missed winners. Force each chosen
trigger to its reference bits for at most M further misses, then use
the projected components. Misses add by the triangle inequality.

## 5. Account across passes

There are at most V₀ = 2hm group visits to ordered splits. At level j
each split visits at most m groups, with at most m/(32768·2^j)
triggers since level-j members have at least 32768·2^j groups.
This applies to true and chosen plans. Charge removals, local cuts,
chosen triggers and true triggers to Mz missed winners. In group units z is at most
10m/32768 ≤ m/2048, summing five geometric allowances (one for the
local step and two for each split). True triggers are included
because they may be needed in the cover. For the integer ledger
scale all group quantities by M if K/M is fractional. The total
order code per pass is O(m) by summing (j+1)/2^j.

Take H = 1+h, c = ⌈log₂(2HM)⌉, b a sufficiently large absolute
multiple of c, and k = ⌈log₂(8192H)⌉ passes. Use Bernoulli p for
bad and trigger masks, c bits per bad win count, geometric mass
(1−p)p^a per degree a and per initial gap count a. For the two
integers per trigger use mass p(1−p)^a instead. With v bad groups,
t triggers and s insertions at a split, the negative log mass of the
true message, apart from the order code, is

    O(cv + pu + s).

Indeed t ≤ v, total degrees are at most 4v, the histogram sums to t
and the two integer columns sum to at most 2u. False records can
be dropped. Each population follows the public traversal. Its true
branch can be chosen online at the next split using the actual
previous passes there. No independence is needed.

Let r₀ be total visits and for i ≥ 1 let r_i count remaining bad
**nontriggers** after pass i across all splits. Each such group
earned at least b bits of reward. Total growth costs O(pV₀) bits
per pass. With at most m insertions, O(m) order bits and T ≤ m
true triggers, for some absolute C,

    b r_{i+1} ≤ C(c(r_i + T) + m).

Choosing b a sufficiently large multiple of c gives

    65536 r_{i+1} ≤ 8m + 3r_i.

Now 4096 V₀ ≤ 2^k m. The recurrence gives 2048 r_k ≤ m, so wrong
bits are at most 2M(r_k + z) ≤ Mm/512. For smaller fixed error
increase the base cutoff, the constant in b and the additive number
of passes. Each visit costs O(kc) comparisons, as claimed.

[GroupPortal.lean](../../LinearMatroid/GroupPortal.lean) checks predecessor
closure, gap arithmetic and the final recurrence. It uses the earlier
[portal](../../LinearMatroid/PortalFlood.lean) and [basis change](../../LinearMatroid/ClockRebase.lean)
work. The grouped traversal and message bound remain written proofs.
