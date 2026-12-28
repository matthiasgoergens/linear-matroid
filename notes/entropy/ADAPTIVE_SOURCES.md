# Ask for the source of a failed certificate

At a fixed scale, keep the same minor, anchors and search reports.
When moving a cutoff crosses a threshold whose position comes
from a small group, compare the target with **the source of that position**.
Then try again. We can reconstruct all the requests from short
messages, even though the requests depend on earlier outcomes.

This gives a simpler proof of the [bounded sharing bound](READ_LIMIT.md)
and [its divergence extension](READ_DIVERGENCE.md). It also allows
unknown dependence patterns, different on different projections.
Only probabilities of boxes are needed. No pair densities, conditional
predictions, moment generating functions or probability bands enter.

## The theorem

Fix any matroid, an order prior Π, a finite hidden variable Z and
a subset S specified by Z. For a known graph G on the labels require
that conditional on each supported order

* each label is in S with probability at least 1/h,
* each nonedge has both ends in S with probability at least 1/h.

Take h,r positive integers. For each z choose a reference Q_z on
almost surely distinct real keys on S with atomless marginals F_i.
These marginals and all dependencies can vary with z. Require for
all one-key events E_i, allowing unrestricted coordinates,

    Q_z(⋂ E_i) ≤ 2^b_z ∏ F_i(E_i)^(1/r).                       (1)

Here b_z ≥ 0 is an optional allowance. Bounded reuse of independent
inputs gives (1) with b_z = 0 and r the reuse bound, by
[Hölder](READ_KEYS.md#1-which-events-suffice) on single keys.

Put L = Σ_i log₂(2 + degree_G(i)) and let D be the mean over z
of the divergence in bits of the conditional suborder Π|S from
the order induced by Q_z. There is an exact deterministic comparison
tree of expected cost

    O_{h,r}(L + I(Π ; Z) + D + E b_Z).                         (2)

It can use the joint law in its design. It sees neither Z nor the
numeric keys. The guarantee is distributional, with free computation
between comparisons. For example take G empty and S always full.
A mixture of exponentially many bounded-sharing models now costs
linear expected comparisons even when every component shares
different pairs of keys perfectly. For a target law differing from
that mixture take Z from the mixture posterior given Π. The chain
rule bounds D by the divergence from the mixture.

## 1. Reuse the same batch

Assume D finite. Use the [projection lift](PROJECTED_PRIORS.md#arbitrary-product-references)
conditional on z. Sample the S keys under Q_z conditional on their
suborder, interpolate the other keys consistently with Π and give
absent labels arbitrary continuous reference marginals for pilot
design. The divergence on S is unchanged. For message arguments
extend Q_z by the same conditional kernel for all other data given
the S keys, choosing any extension off the target support.

Learn the orientations of G once as in [sparse projections](SPARSE_PROJECTIONS.md#2-use-the-graph-only-where-it-is-affordable)
in O(L) expected comparisons, and retain them publicly. Use the
[fresh-chain pilots](READ_KEYS.md#2-pilot-and-frozen-searches)
with m doubling from m₁, d = 2^(−m), s active labels and
ceil(γs + nd) pilots. Write A = Σ ms. Classify a label as high
if log₂(2 + degree_G(i)) > m/a for a large constant a.
The sum of m over active high labels is at most 2aL.

Start each stage with each active label requesting itself, plus
both directions of each active low-low edge of G. Perform
J = 4096hr rounds. In each round do the following.

1. Propagate the two extremal slots along the oriented comparisons
   and sort inherited groups of size at most K. Use the
   [asymmetric local tests](READ_LIMIT.md#asymmetric-requests).
   Thus i freezes its requested labels and all members of small
   groups whose source it requested.
2. For every charge in either orientation find the outside threshold
   y by the two local scans and its inherited source j. If the
   group of j is small, add a request i → j for the next round.
   Compare these pairs and retain all requests within the stage.

Use exactly the same active labels and raw slots throughout. Take
the union of certified decisions only at the end. Keep the pilots
and combined fates for subsequent stages, forgetting private traces.
Each round is sound by predecessor inclusion. The number of charges
in each round equals the number undecided by that round alone by
rank cancellation. In particular it bounds the actual survivor count.
A small-group charge cannot point to a requested source, since then
y would be frozen. Hence each ordered pair is charged through a
small group **at most twice per stage**, once per orientation in
a single round.

Let C be total charge weight over all rounds, each charge weighing
m. Doubling gives

    A ≤ m₁ n + 2C/J.                                          (3)

Sorting survivors at the first scale ≥ log₂ n is covered by the
same right hand side up to constants. All other comparisons cost
O_{J,K}(L + A) in expectation including the pilots and new edges.

## 2. What one message fixes

Drop high targets. For a large group or a high source require only
i ∈ S. Otherwise require i,j ∈ S, possible with probability at
least 1/h since this pair is a nonedge of G. The charges depend
only on Π and independent coins. Thus coverage retains at least
1/h of the expected remaining weight. **After** coverage discard
crowded heavy and excessive light hits. The pilot bounds in
[READ_KEYS](READ_KEYS.md#2-pilot-and-frozen-searches) apply unchanged
with Z including S. Each label pays at most twice per round. For
retained weight W and B = L + I(Π ; Z) + D + E b_Z we get

    E C ≤ h E W + O_{h,J,a,γ}(B).

Fix z and the independent tape. Use the [pilot message](READ_KEYS.md#3-the-common-message)
with public G orientations, all pilot reports, combined fates and
sorted frozen anchor bins on the overlaid d²/8 grids. For **both**
orientations in **every** round include charge flags, pointers,
point flags, small group orders, completion basis, frozen predecessor
sets and both scan tables as in [the scan code](SPARSE_PROJECTIONS.md#3-recover-the-right-endpoint-to-test-against).
Starting at the initial graph the decoder recovers y and j for
each charge and hence the entire next request graph. No list of
arbitrary label IDs is needed. A vertex requests at most
1 + 2^(m/a) + 2J labels. Pointers use the underlying undirected
graph, whose total degree is at most twice the request count.
Concavity and the scan code bound this cost per round by
O(s(1 + log K + log J + m/a)).

Supply the frozen reports of high sources and all large group
sources, using O(aL + JA/K) bits. Also supply sources receiving
at least M retained unsupplied arrows at a stage, counted across
rounds, at cost at most 4JA/M in the first message only. Mark all needed classifications and
subsets below by O_J(s) bits per stage. Excluding these popular reports, the expected common
length is at most

    O_{J,a,γ}(B) + δ E A,                                    (4)

for arbitrarily small δ, by first taking K,a large, γ small,
then m₁ large. We will need δ small **depending on M**.
In the second message mark popular sources’
positions but omit their reports. Thus (4) holds for the first
message with an additional 4J E A/M, and for the second without it.

For any fixed message the probability of all its necessary one-key
tests is bounded by (1). If the sum of their marginal surprisals
is T, one test per distinct key, then

    E T/r ≤ E length + D + E b_Z.                             (5)

Indeed the message has reference probability at most 2^(b_z−T/r).
Average negative log reference probability and use data processing
and the prefix inequality conditional on z and tape. These tests
are evaluated under the original reference, without conditioning
on the message.

## 3. Turn each arrow into a one-key test

For a supplied source the [endpoint rule](READ_LIMIT.md#4-compress-the-selected-arrows)
forces one raw bracket of i. Its outward rounded mass is at most
√d. For an unsupplied arrow i → j, use the same endpoint rule
as a function of key j alone. Infer its report from the anchor
bins. On collisions with any report boundary return a special
symbol instead, of marginal probability at most d (at most 8/d
boundaries). An anchor's category is already known. Otherwise
the rule predicts one bracket of i or fails. Specifically, a
left follower of an anchor lies in the following elementary gap,
a right follower in the preceding one. A promoted source stays
in its heavy singleton gap. A nonpoint uses the first or last
gap of its reported group. Reject predictions of heavy or
excessive target brackets.

For each possible report v of the charged label i let q_v be the **marginal**
probability under F_j of predicting v with this fixed message.
Put t = 2^(−m/4). Classify the arrow by its true target report.

* If q_v ≥ t, test i. There are at most 1/t such reports and
  each allowed rounded bracket has mass at most t². The union has
  mass at most t. Count only allowed reports in this union.
* Otherwise, **given v**, test j. Prediction of v or a boundary
  collision has mass at most t + d ≤ 2^(−m/8).

This works even when the two keys are identical up to a shift.
The remaining question is how to pay for sending v.

## 4. Send a target report only when it tests many sources

Let U count the weight of supplied and first-case arrows. In the
first message test each target once at its largest such scale.
Since each target pays at most 2J times per stage, doubling saves
weight at least U/(4J). By (4)–(5),

    E U ≤ 16rJ [O(B) + (δ + 4J/M) E A].

Choose M large and δ small to make the coefficient at most J/(16h).

For the remaining arrows of total weight F = W − U use the second
message. At each stage let e be their number. Every destination
receives fewer than M and each ordered pair occurs at most twice.
There exists a subset I of targets reaching u distinct destinations
with

    u − 64r |I| ≥ p(e/4 − 64r s),       p = 1/(2M).

Indeed retain targets independently with probability p. A destination
with l distinct incoming neighbours is hit with probability at least
lp/2 by inclusion-exclusion. Sum and use Σ l ≥ e/2. Choose a
maximiser, allowing the empty set. Mark I and send the true frozen
report of i once for each i in I in at most 2m bits **in addition** to
(4). All arrows and their classifications are known. For each
reached destination test one incoming arrow from I, keeping only
the largest such scale across stages. With Y = Σ m u and
X = Σ m |I| the extra cost is at most 2X and T ≥ Y/16.
Equations (4)–(5) imply

    p(E F/4 − 64r E A) ≤ E[Y − 64r X] ≤ 16r [O(B) + δ E A].

Thus E F ≤ 256r E A + O(B) + (64rδ/p) E A. With J as chosen,
decrease δ further to make this at most J E A/(8h) + O(B).
Substitute both bounds into (3) to obtain E A = O_{h,r}(B).
Fix a tape by averaging over the prior. Correctness is independent
of all probability estimates.

## Scope

[Lean](../../LinearMatroid/AdaptiveSources.lean) checks freshness, uniqueness
of the charging round, the marginal union arithmetic, the savings
from sending one report and final absorption. [Tests](../../scripts/check_read_graph.py)
run five rounds on binary and Vámos examples. The full comparison
and information argument is a written proof. The theorem still
needs a suitable law or projection. In particular the suborder
obstruction in [READ_DIVERGENCE](READ_DIVERGENCE.md#a-limitation-for-all-references-satisfying-1)
already uses only boxes for a single full reference.
