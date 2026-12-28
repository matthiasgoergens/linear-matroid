# How many winners can a region gain or lose?

Let P be the strict partial order given by any comparison transcript.
For a set A, take all linear extensions of P, run cheap-first greedy
in the given matroid on each, and record the number of winners in A.
Write

    R_P(A) = largest count − smallest count.

For every full binary tree T with the labels as leaves, **deterministic**
exact optimisation given P takes at most

    Σ_{A in T, A ≠ root} R_P(A)

further comparisons. There is also an O(n log₂(2 + max_A R_P(A)))
bound. The counts involve no unknown weights. We may minimise either
bound over all trees by structural search. The sum bound is symmetric
in A and its complement at each cut, since every basis has the same size.

In particular a preparation costing expected O(n) comparisons and
producing expected O(n) minimum total range suffices for the general
problem. It may leave every individual membership undecided.
Whether such a preparation always exists is open.

## The exact identity

Call a label unsettled if it wins in some extension and loses in another.
Compute these bits for free, for instance by enumerating extensions.

**If the unsettled labels of A form a chain in P, their number is
exactly R_P(A).** Even the identities of the settled winners and
losers can be forgotten for purposes of comparing weights. Retain
the comparison transcript, including its transitive consequences.

Here is the simultaneous attainment argument. For any chain L there
is one extension in which every x in L has exactly its strict P
predecessors before it. Order all labels y by decreasing inclusion
of the sets

    S(y) = { z in L : y precedes z in P }.

These are final segments of the same chain. On ties put chain labels
first, then use any fixed linear extension. This respects P. In fact
y preceding x implies S(y) contains S(x), strictly if x is in L
because x itself belongs to S(y). Conversely, if y is incomparable
with x in L, all chain successors of y are strictly above x. Thus
S(y) is contained in S(x) and y comes after x, even in a tie.

Reverse P, apply the construction and reverse the answer. This gives
a second extension in which each x in L is preceded by everyone
except itself and its strict successors. Diminishing returns now
sandwiches the membership of **every** chain label in **every**
extension between these two greedy answers. This extends the
[early and late completions](../entropy/CHAIN_SANDWICH.md) to arbitrary
comparisons among the outsiders.

Apply this with L the unsettled labels of A. The first extension wins
all of L, the second none. Everyone else in A has fixed membership.
Subtract the counts. Without the chain condition the identity can
fail badly, as the entire ground set of a nontrivial uniform matroid
with no comparisons shows.

## Merging

Visit the tree bottom up. Maintain the full transcript Q, initially P.
At a leaf the unsettled list is empty or a singleton. At a parent
remove any newly settled labels from the two child lists. Merge
the remaining lists by weight, recording the comparisons in Q.
Now discard all settled labels at this node and pass the surviving
sorted list upwards. One may compute both endpoint orders above
instead of enumerating extensions after the merge.

Once settled, a label stays settled under every refinement. Hence
every unsettled label of the parent is on the merged chain. The
identity gives exactly R_Q(A) survivors, at most R_P(A) since the
set of possible counts only shrinks. The root has range zero. Return
the greedy answer on any final extension.

A merge uses at most the sum of the two input lengths. Each child
list is charged once. This gives the displayed bound including for
a completely unbalanced tree. The second bound follows from the
[unequal-list merge accounting](DELAYED_BOUNDARY.md#comparison-accounting)
with no stopping keys. Labels dropped between merges can be charged
as retirements at that point. There is no total computation bound here.

## Strict gain over a pair of cuts

Each primal cut in [the earlier bound](DELAYED_BOUNDARY.md) certifies
a lower bound on the winner count in every extension. Each dual cut
does the same for losers. Thus R_P(A) ≤ w(A) for every A. This also
removes the random set-extrema step from all those comparison bounds.

For a connected example take m ≥ 2 parallel pairs (aᵢ,bᵢ), truncated
to rank m−1. The transcript says just aᵢ before bᵢ for each i. Take
A to consist of all the a's. Exactly m−1 of them win, and every one
can be the loser. Thus the range is zero.

In the earlier primal cut test a nonempty protected set can delay
at most one outside label. The other m−1 pairs already span, so
the primal guarantee is zero. In the dual no b is known cheaper
than any a in the original order, so no outside label can be delayed
for a nonempty protected set. The dual guarantee is |A|−r(A) = 1.
The earlier width is m−1. This is a separation at a fixed cut.
For the new algorithm, every proper nonempty subset of A has range
one, so even a comb on the a's costs only linear comparisons.

[Crossing cuts](RANGE_UNION.md) of range one can have union and
intersection of range half the comparison height, even on a cycle
with parallel edges. A height-dependent upper bound matches in order.

## A warning about choosing the tree

Range is symmetric but can fail submodularity even after splitting
off all zero cuts. Use the rank-two binary matroid with three parallel
classes {a}, {c}, {b,d,e}. Learn only a before e and c before d.
The possible answers are exactly

    ab, ac, bc, cd, ae.

Indeed greedy takes the first two distinct classes. To take d it
must already have taken c, and to take e it must already have taken
a. Each displayed pair can come first in the indicated order.

For A = {a,b,d} and B = {a,b,c}, the two ranges are one each.
Their intersection {a,b} has range two, and their union has range
one. Thus 1 + 1 < 2 + 1. Every proper nonempty cut has positive
range. Constancy on the first three answers would put a,b,c on
the same side, and the last two would then force d,e to join them.
So ordinary submodular connectivity arguments need a further idea.

## Verification

[ChainRange.lean](../../LinearMatroid/ChainRange.lean) constructs the first
linear extension, proves the simultaneous greedy bounds in both
directions and proves the exact count identity for arbitrary transcript
relations satisfying the strict partial order axioms and admitting
an extension. The count is over a supplied list, used here with one
occurrence per label. The tree traversal and cost analysis are written
proofs.
