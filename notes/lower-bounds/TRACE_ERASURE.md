# Charge just the failed tests

[Common erasure](COMMON_ERASURE.md) works with adaptive
[ordered rows](CELL_GATE.md). Here is a bound for any transcript.
The error term may still be large.

At x a row ID i names a known sequence of tests x < key with a
passing prefix, including a free option zero that always passes.
Keys are original labels. The prefix property holds in all remaining
completions. The same ID can serve unrelated lists at different targets.

For each proposed Z of size at most λn list claims at x outside Z
using at most d rows each, one test per row. Each claim specifies
a cocircuit through x whose members outside Z other than x must be
dearer than x if its tests pass. Use for instance the [short proof
test](HIDDEN_PEEL.md) with one ID per endpoint. Write g for the
maximum number of targets with passing claims for any one Z.

## Run the search before pricing failures

Fix ε in (0,1) and a constant positive visit limit t. Use
R = ceil(2t/ε) rounds. Each round pick one Z allowing the most
as yet unpredicted targets with surviving claims. Visit each such
target with one such claim and test its requests. Predict it on
a pass or after t visits. On every failed ID at x, probe that
row and henceforth permit only certified passing options on that
row at x. In particular no ID can fail twice at x.

For the probes use one pool of records throughout. For each
completion, Z and target mask feasible with passing claims, choose
one passing claim per target by minimising the sum of powers of two
on its distinct real keys, cheaper keys more costly. Exclude requests
for strict self-comparison. Fix a public tie break for identical key
sets, including row and cocircuit choices. For fixed Z and mask,
the total key histogram determines the record by the
[histogram proof](CHAIN_CLAIMS.md#how-to-count-the-possibilities).
Hence L ≤ 4ⁿ binom(n+dn,n) records suffice. Use them only
to forecast probes. Optimise over the full surviving menus.

There are at most dtn activations. Apply the [row lemma](../prices/CHAIN_PROBE.md#the-row-lemma)
to these adaptive rows with constant depth b large enough that
(dtn + log₂ L)/b ≤ εn/2. The fixed record attaining g can lose a
target only at an activation where its forecast option passes but
is beyond the certified prefix. This counts at most εn/2 targets.
Thus with W the final prediction each round visits at least
g − |W| − εn/2 targets, and all rounds together visit at most nt.
This proves |W| ≥ g − εn in O(n) comparisons.

## Price the execution

Keep one passing visit per prediction that passed, and all t visits
per remaining prediction. For each retained visit j let Fⱼ be its
failed IDs. Let U be the union of the R erasures. For each label y
outside U form the hypergraph

    H(y) = { Fⱼ : y belongs to the visit's cocircuit and precedes its target }.

It contains no empty edge. Let h(y) be its minimum hitting set size,
zero for an empty family. These numbers can use the actual order.
For 0 < q < 1 we have the deterministic guarantee

    (1 − (1−q^d)^t) |W − G| ≤ |U| + Σ_{y outside U} (1−(1−q)^h(y)).

Choose one minimum hitting set per y, then independently mark IDs
with probability q. Delete U and every y with a marked hitting
set member. The right side is the expected deletion size. A target
is hit if all failed IDs of some retained visit are marked. A pass
is an automatic hit. Otherwise the t trials are independent at this
target since failures never recur there. A surviving hit wins in
the restriction since all earlier competitors in that cocircuit
were deleted. Surviving hit losers cost at most the deleted original
winners by rank monotonicity. Deleted hit losers cost at most the
deleted losers. Taking expectations gives the inequality.

In particular h(y) is at most d times the maximum number of disjoint
edges in H(y), by taking the union of a maximal disjoint family.
One can also charge one failed ID per earlier competitor per visit
and pay for distinct (ID,y) pairs. All such assignments can be made
after the execution. For a uniform bound Dn on these pairs take
q = ε/(4D), D ≥ 1, t = ceil(q^(-d)) and λ = ε/(4R). This gives at
most εn false positives. D must work for the resulting visit budget.

## Applying this to comparison paths

* Cover each endpoint's upset by a bounded number of known subsets
  of that upset with known minima. Test these minima. Paths through
  u can use the single test x < u for the entire upset of u.
  Include the endpoint itself. A cheap competitor reached via u
  charges ID u. Linearly many total incidences of the distinct sets
  suffice even for quadratic reachability, as with n/3 sources
  pointing to one hub with n/3 leaves.
* Use [groups of binned endpoints](CONE_BINS.md). Each z requests
  its own test and that of its bin maximum. Use one ID per endpoint
  and one per group, with the group's bin maxima in decreasing order
  as options. Combine requests in a group by taking the strongest.
  An earlier y reached from z charges the group if that boundary
  test fails. Otherwise z and y must be in the same bin, using the
  first bin whose maximum reaches y, capped at the last. Charge z.
  Thus group union sizes plus same-bin incidences suffice, transferring
  the high-girth example there to hidden common deletion.
* For intervals through a designated position on each of many
  unsorted lists, use two rows per list as in CELL_GATE. An interval
  charges only its list's relevant side. Linear total list length
  suffices even when the individual intervals have quadratic total
  length.

Preparation costs extra. We have no bound small enough for all sparse
transcripts. [Marking levels](MARK_LEVELS.md) can select different
representative claims at different targets, which may require too many
distinct erasures.

[Lean](../../LinearMatroid/TraceErasure.lean) checks promotion, the per-outcome
charge, activation implication, same-bin calculation and transversal
bound. The algorithm and probability proof are written.
