# Learning just enough order to break up large exchanges

For arbitrary subsets of pairs see [graph entropy](../entropy/GRAPH_ENTROPY.md).
That bound has an extra log log factor on the entropy term.

Let a known family of forbidden sets on n labels have sizes between
2 and d. Call a set good if it contains no forbidden set. We want
to partition the actual strict weight order into **consecutive good
blocks**, without learning the order inside them. The partition need
not be unique. All structural tests are free.

**Theorem.** Give any distribution w on proposed ordered partitions.
There is an always correct algorithm using, on each input, expected

    O(d n + log₂(1/w(A)))

comparisons for **every** correct proposal A of positive mass. A
proposal is correct when its blocks are good and consecutive in the
given order. Thus a menu of exp(O(n)) proposals with one correct
member suffices for fixed d. The blocks may have arbitrarily different
sizes. No size profile or correct proposal is identified in advance.
Under a prior we can use the law of any such partition A and pay
O(d n + H(A)) on average. Below we also give an explicit bound when
all proposals fail.

This differs from [bucket advice](../entropy/BUCKET_ADVICE.md). Here we require
a structural test on a block. We get exact consecutive groups with
that property, however large the groups. The algorithm works directly
with proposal weights and needs no minimax compilation.

## Application to arbitrary matroids

Fix preliminary comparisons P and their [possible-exchange
graph](../exchanges/SWAP_COMPONENTS.md). Use as forbidden sets the cliques of
size q+1 in this graph, for any q ≥ 1. Once the blocks are known,
record the comparisons between blocks. Possible exchanges only
disappear as the order is refined, and no cross-block edge remains.
Hence the new clique number is at most q. Apply
[clique peeling](CLIQUE_PEEL.md) to finish in at most
(q−1) min(rank,corank) more comparisons. At q = 1 the blocks
themselves settle the answer.

In particular **a sufficient condition for the main conjecture**
is a linear-comparison preparation giving P and weights under which
some consecutive partition into blocks of bounded induced clique
number has expected description length O(n) on each order. We can
also target just a constant fraction of labels. For a known target
set U forbid only (q+1)-cliques meeting U. After the split, every
simultaneous circuit through a target has size at most q, since it
is a clique. [Mixed peeling](MIXED_PEEL.md) decides the targets in
at most (q−1)n further comparisons. Expected constant-fraction
progress on every minor suffices by contraction and deletion.

A different choice forbids pairs from different clone classes.
Here clones are labels whose transposition preserves the matroid.
Inside a monochromatic block any internal order is equivalent up to
permuting labels, even after contracting all earlier blocks. Find
the block's rank increment for free and select that many cheapest
members. This costs O(n) comparisons over all blocks. More generally
use any known symmetric groups of interchangeable labels.

### An entropy bound for reporting comparisons

Colour the labels arbitrarily. Request the outcome of **every**
comparison across different colours, with no requests within a
colour. On a known prior, if this entire report has entropy H bits,
its optimal expected cost lies between H and O(n + H). The lower
bound follows from binary coding. For the upper bound forbid every
cross-colour pair. The maximal monochromatic runs are determined
by the report. Two same-colour labels share a run precisely when
they compare identically to every differently coloured label.
Different-colour runs are ordered by their comparisons, and
same-colour runs are separated by a run of another colour. Use
these maximal runs as the hidden proposal.

The bound composes for overlapping requests. For example, a known
graph can be covered by complete multipartite subgraphs using a
total of m vertex occurrences. For fixed such subgraphs, reporting
all graph-edge directions costs expected O(m + H) where H is the
joint entropy of those directions. Use the law of each report
conditional on earlier reports, forgetting internal comparison
traces. The conditional entropies sum to H since the tuple is
equivalent to the full report. Adaptive calls can likewise be charged
by their conditional entropies and sizes when chosen from the earlier
reports. This gives a way to buy comparisons relevant to a matroid
without encoding the whole order. It makes no assertion that a
linear-volume cover or low report entropy always exists.

## Algorithm

Keep a single distribution of proposal weights throughout the run.
For a current set V of size at least two do the following.

1. Sample each label independently with probability 1/2. Redraw if
   all were sampled. Recursively partition **just the sample**, using
   the original forbidden sets contained in it. Empty and singleton
   calls are immediate.
2. Merge adjacent sample blocks while their union is good. Find
   the minimum and maximum of each resulting block by scans, using
   a singleton just once. These anchors form a sorted chain.
3. Locate each nonsampled label in its exact gap among the anchors
   using the weighted search below. Internal sample labels already
   have a known gap between their block extrema.
4. Independently refine each gap. Stop whenever the label set is
   good. Otherwise split into halves by linear median selection and
   recurse on both halves. Concatenate the resulting blocks and
   singleton anchors in order. Merge adjacent good unions again.

Only step 1 creates another sampling call. All merges use no weight
comparisons. A left-to-right pass suffices since enlarging a block
cannot make a previously bad union good. The output is certified
by actual comparisons, even for a menu of entirely false proposals.

### Why five slots suffice for a correct proposal

Restrict the same hidden partition A to the current sample, dropping
empty intersections. Its blocks are consecutive and good. Any one
such block can contain at most four anchors. Among sample blocks
meeting it, at most one can be entirely inside it, since two
adjacent ones there could have merged. A block extending out the
left can contribute only its maximum, and a block extending out
the right only its minimum. A full block contributes at most two.

Consequently if x is being located, the number j of anchors in
strictly earlier proposed blocks predicts the true slot i (number
of cheaper anchors) to within

    j ≤ i ≤ j + 4.

This is true simultaneously at every recursion level. A label is
located at most once, on the unique level where it first fails to
enter the recursive sample.

For a menu known to contain a correct member, charge each proposal's
current mass to each of its at most five allowed slots. Probe a
weighted median slot by testing its two bounding anchors (one at an
end). On failure retain the indicated side, which has at most half
the search mass. On success retain only proposals allowing the
found slot, with their original masses. If W and W' are the live
masses before and after this search and f probes failed, then

    2^f W' ≤ 5 W.

A correct proposal survives, so there are at most
n log₂ 5 + log₂(1/w(A)) failed probes altogether. Successful
probes add at most n. For unconditional correctness on an exhausted
search one can fall back to ordinary binary search. The next
variant always gives positive mass to every slot.

### Arbitrary slot forecasts, even wrong ones

Allow each proposal to be any function of the revealed information,
predicting an integer slot j before each location. Give slot i a
fraction

    1 / [3(1+|i−j|)(2+|i−j|)]

of that proposal's mass. These fractions sum to at most one by
telescoping on either side. Probe weighted medians as above and
multiply each proposal weight by its fraction at the actual slot.
The number of failed probes is bounded by the log of the initial
to final total mass ratio. Thus for every predictor a we pay at most

    O(n + log₂(1/w(a)) + ∑_{locations} log₂(1+|i−j_a|))

comparisons for all searches, pointwise. Use the expectation of
this bound together with O(d n) for other work. The predictor can
use the actual identities and order of this level's anchors. For
the partition forecasts above this proves the main guarantee even
off promise.

For example fix a proposed ordering of good sets with arbitrary
interleavings in the actual order. For x let rₓ count the maximal
contiguous pieces of its proposed block in the actual order, and
let eₓ count comparisons involving x that contradict strict block
order. With the same forecast j, we have |i−j| ≤ eₓ + 4rₓ.
Each piece contributes at most four anchors by the preceding
argument. This gives a deterministic description of the error
charge without knowing which samples will be drawn.

## Why the gaps are affordable

Condition on the order and the current sampling input V of size m.
For analysis alone coalesce the true order on V from singletons
to a partition into good blocks with every neighbouring union bad.
This partition is fixed before sampling and can differ from A.

Let a gap meet s of these analysis blocks. The sample labels in
the gap all belong to one good sample block, or there are none.
Fix a label x and look to one side of its own analysis block. If
the gap of x contains 2j whole consecutive blocks starting there,
pair them consecutively. Each pair has a fixed forbidden witness
of size at most d in its union. None of the j witnesses survived
sampling in full. Their supports are disjoint. Thus the event has
probability at most

    2 (1−2^(−d))^j,

where the factor two allows for conditioning the sample to be proper.
Count only nonanchor x, setting s(x) = 0 at anchors. On each side
there is at most one further partially covered block. The geometric
tail gives E s(x) = O(2^d), and hence E log₂(1+s(x)) = O(1+d).

A gap of size g meeting s blocks costs O(g(1+log₂ s)) comparisons
to refine when nonempty. At depth j there are at most s−1 bad
intervals, since each must contain a boundary strictly inside.
Each has size at most ⌈g/2^j⌉ and no split is needed when 2^j ≥ g.
Charge g per level through ⌈log₂ s⌉, then sum the geometric tail.
Charging this cost to the labels of the gap gives O(d m) expected
comparisons at this level. The expected sample size is at most m/2,
so all levels together cost O(d n), including finding extrema.
No claim about RAM time is intended.

## Checks

[RunAdvice.lean](../../LinearMatroid/RunAdvice.lean) proves the four-anchor
bound using extremal proposal indices, weighted probe and telescoping
inequalities, a forecast charge, the single-location count, the missed
witness implication and the per-depth split budget. The reduction
to these statements, sampling estimates and matroid applications
remain written proofs. [The reference implementation](../../scripts/check_run_advice.py)
uses rational slot masses and randomised linear-expected selection.
It tests arbitrary forbidden sets and binary matroids with duplicate
columns, including menus where every proposed ordering may be false.
