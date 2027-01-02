# Finding the useful outsiders by set maxima

[Common pivots](COMMON_PIVOT.md) handle linearly many hidden deletions in two-sided requests. Even uniform matroids can require exponential libraries if the flats are fixed in advance.

[Sampling requests](BLOCKER_SAMPLE.md) recovers nearly full packings behind o(m/log m) unknown deletions, even beyond any fixed number of runners-up.

The [fixed pool obstruction](SHIFT_POOL.md) uses special anchor orders.
Here is an expected linear comparison test that works without knowing
a direction or even having a grid. It recognises its own success.
The guarantee is conditional on the given matroid and actual anchor
order. Outsider weights can be arbitrary.

## A graph test

Use the directed graph representation in the fixed pool construction.
For each destination b request the **dearest** anchor among its
predecessors. Let h be the number of different answers. For each
different answer y_a keep one destination that returned it, and ask

    Is x_ab cheaper than y_a?

Cheap replies count against A and dear replies against X. Thus h > 2k
decides the duel. This costs expected O(m) comparisons by the
[set maxima bound](../../THEORY.md#verification-and-sampling) on m
sets of m keys, even if the edge set is quadratic.

Indeed the tested outsiders have different sources and destinations.
In M/Z a cheap reply wins its source class when only tested outsiders
and anchors participate. In the reverse scan on M*/Z a dear reply
wins by its destination coordinate. All anchors touching that
coordinate are cheaper and all other probes avoid it. Restoring
outsiders cannot increase the number of anchor winners. The
[two scans](ANCHOR_BARRIER.md#two-scans-and-a-single-ambiguous-anchor)
therefore certify the counts for every completion.

Every direction in the lower bound has h ≥ s because each matched
source is the dearest predecessor of its destination. Thus **one
algorithm covers the union of all those anchor orders, with no
promises about the positions of the outsiders or hidden labels**.
The lower bound on fixed pools still applies to this wider class.

The exact minimum of h over all orders is the minimum size of a set
of sources meeting every predecessor set. The answers always form
such a set, and putting a minimum set last suffices. In the complete
upper triangular graph the first vertex can answer every request.
So this particular algorithm can stall at one vote.

## Discarding a few popular answers

Request instead the top r predecessors of each destination, or all
if fewer, for constant r. This still costs expected O(m). For any
D ⊆ Y, ignore destinations whose list is exhausted by D. Let h(D)
count distinct first surviving answers. Choose D by free search to
maximise

    h(D) − |D|.

This many votes in total are certified. Use one comparison per
different surviving answer as before. Cheap votes still count in
full. Dear votes win the reverse scan with D deleted. Putting D
back loses at most |D| outsider winners since each insertion adds
at most one winner and never promotes an old loser. Subtract the
penalty from the dear count, flooring at zero.

For example take loops and edges from the first vertex to everyone
else. With that vertex dearest the first test gives one vote.
Taking r = 2 and deleting that answer gives at least m−2.
The selection of D is adaptive but its entire menu of possible
successors was computed by one set query batch.

## A test on arbitrary matroids

Let U = M/Z and V = M*/Z. Fix O(m) flats in each, independently of
weights. For each U flat H request the cheapest anchor outside H.
For each V flat K request the dearest anchor outside K. Skip flats
with no outside anchor.

Find by free search a largest J ⊆ X with the following witnesses
for each x in J.

* Flats H,K both omit x and contain J−x.
* The two answers for H,K are the same anchor t.

Compare x with t. If cheaper, x wins the U scan on Y ∪ J since H
contains every predecessor. If dearer it wins the reverse V scan
by K. Again |J| > 2k suffices. We can also use distinct answers
if previous comparisons certify that the V answer is no dearer
than the U answer. Either endpoint then works. We do not spend
comparisons on finding all such inequalities.

The graph case uses coordinate hyperplanes in the two representations,
intersected with the ground set. The U answer is just the row anchor.
The same deletion trick works in V for arbitrary flats using their
top r outside anchors. In U one may independently discard cheap
anchors and charge their number against the cheap votes.

[Lean](../../LinearMatroid/FlatVotes.lean) proves the local two-way
win from the two predecessor bounds by rank diminishing returns.
The batching, search and deletion allowances are on paper. The open
issue is how to choose a small family of flats giving enough votes
when neither the graph test nor [directed cuts](DUEL_CUT.md) suffice.

The [graph checker](../../scripts/check_flat_votes.py) tests the top-two
rule for every deletion set on all upper triangular graphs of sizes
two through five. It enumerates the full orders for size two and
samples forty per graph for the larger sizes.
