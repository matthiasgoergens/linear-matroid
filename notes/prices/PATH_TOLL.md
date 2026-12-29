# Which labels can afford their own path through interval minors?

[Selecting a union of paths](../pivots/RELAY_FOREST.md#picking-blocks-from-unrelated-branches)
lets us abandon siblings without sending their depths.

[Keeping selected rows](../certificates/ROW_BLOCKS.md) lets us abandon
expensive parts of an unknown decomposition. Here is a path test for
**individual labels**. Its cost takes no average over the paths we
abandoned. Even if sorting the remaining input would be expensive, a
constant fraction of cheap paths on each minor suffices for expected
linear comparisons.

## Put a price on a split

Minimise in strict order. Fix a public binary tree of consecutive rank
intervals with singleton leaves, for example balanced bisection.
Start with the connected components of the matroid. At depth d a
node U lies in a rank interval I. Split I at its prescribed boundary
and take the connected components inside each half of U. Use the
fundamental graph of the actual optimum G, with edges from winners
to exchangeable outsiders. Equivalently these are the components
of ordinary interval minors, contracting all earlier labels and
restricting to the interval, by the [projection identity](../structure/HIDDEN_HIERARCHY.md#why-actual-cuts-respect-the-hidden-tree).
A node entirely in one half has a single child, itself one level
deeper. Stop as soon as a component has at most a labels, a ≥ 1.

For each set U choose a public prefix code for its possible depths.
It may depend on G and the identity of U, which the decoder will
know. Write l(U,d) for the code length. Require O(n) total length at
the roots. A default is the [integer code](../../LinearMatroid/PriceDifferences.lean)
of d, of length 2+2 floor(log₂(max(1,d))). For balanced bisection
one can also offer a signed offset from ceil(log₂(n/|U|)), taking
the shorter code with a flag. This is cheap for a component occupying
a constant fraction of its rank interval.

At U with k children V charge **each label of U** the toll

    max(0, k + Σ_V l(V,d+1) − l(U,d)) / |U|.                  (1)

Let T(x) be the sum on the path to the first small component.
For the default code every one-child step costs at most 3/|U|.
A connected component of size m can persist unchanged through m
bisections for total cost at most three per label. A split into many
pieces can cost more. The depth terms pay for identifying the
addresses at which we stop, including the ones we give up on.

## Pointwise guarantee

Fix B ≥ 0 and 0 < ε < 1. In deterministic O(n(1+B)/ε) comparisons
one can prepare the [row test](../certificates/ROW_BLOCKS.md) with
cap a and score at least

    s − 35h ≥ |{x : T(x) ≤ B}| / 2 − 35 εn.                   (2)

The search can choose either polarity. No path, optimum or promised
distribution is provided to the algorithm. Even the split tree can
be chosen in hindsight from a menu of exp(O(n)) trees, since a
binary tree on n ordered leaves costs O(n) bits. Use one fixed code
rule or a similarly sized public menu of rules. All unweighted work
is free.

**Prune.** At each node stop before splitting if the new cumulative
toll would exceed B. All its labels have paid the same so far.
Thus every label with T(x) ≤ B reaches a small component. Write K
for the sum of the child counts at performed splits and A for the
sum of code lengths at the resulting frontier. Sum (1) times node
size over the splits. Internal depth terms cancel. We get

    K + A ≤ Bn + Σ_roots l(U,0).

In particular even a pruned child has its stopping depth paid for.

**Encode.** Send G. First recover the frontier *without addresses*.
Send the degrees of a spanning tree in each frontier component, in
unary on all labels. Decode any forest of those degrees on the
fundamental graph. Each edge between different frontier components
joins disjoint intervals. Indeed its ends were together until a
split sent them to opposite sides, since adjacent labels in the
same half stay connected. Thus every crossing goes strictly forward
in left endpoint. The sum of head minus tail left endpoints is fixed
by the degrees and zero. The decoded forest is internal, and its
edge count forces it to connect each component. This is the
[closing-block degree trick](../general/SEAL.md#2-send-the-partition-in-linear-bits-without-its-order).
Now send the depth once per frontier component, using A bits.

Each label's word is the left/right address of its frontier interval.
Use the [stopped word code](PRICE_DIFFERENCES.md#2-stopped-words-and-active-components)
on the fundamental graph. Internal edges have equal words and crossing
edges point forward on disjoint prefixes, so the sentinel condition
holds. At depth j ≥ 1 the active components on equal j-bit prefixes
are precisely the children created at depth j. This follows by
induction, since a stop removes a whole component and restricting
to one half cannot reconnect two components. Thus the total literal
digit count is exactly K. The entire message costs O(n(1+B)) bits.

**Probe.** Give every winner the gap after the last rank of its
frontier interval and every outsider the gap before the first.
For each crossing x → y this gives

    rank(x) ≤ gap(x) ≤ gap(y) < rank(y).

Internal edges need no guarantee. Enumerate messages up to the
budget and run [price search](PRICE_CHAIN.md). Outside εn exceptional
labels all crossings are certified. In the existence proof keep the
winning rows of all small frontier components except exceptional
rows and suspend exceptional columns. Every retained component has
size at most a. Alternatively reverse the order and dualise *after*
the comparisons. The same proved edges reverse and we can keep the
other side of the small components. Take the better side, losing at
most 35 per exception. This proves (2). The actual public search
can maximise the score without decoding the true message.

## What a counterexample must do

For fixed a and B, a positive fraction of affordable labels on each
input of every minor implies exact expected linear comparisons.
Choose ε sufficiently small, sort the small blocks and use the
half-sample recursion. The conclusion also holds with a growing
cap when the public search requires a uniform linear local solve
budget and the small frontier projections satisfy it, including
after dropping rows and columns.

More quantitatively, on the [record priors](../entropy/DECISION_PRICE.md)
of ratio R, take a uniform random label X. If the cost per label of
solving arbitrary blocks of size ≤ a is bounded by L(a), then

    Pr[T(X) ≤ B] ≤ 70ε + O(((1+B)/ε + L(a))/R).

One may maximise the *count* of affordable labels over the whole
menu before drawing X. Indeed (2) works for every message in one
search, and the simultaneous row bound charges the maximum score.
If R diverges and L(a) = o(R), even thresholds B = o(R) capture
only o(1) probability by letting ε decrease slowly. This is stronger
than requiring a large mean path bill, which might come from a tiny
expensive part of the input.

The test alone does not settle the conjecture. For example take
many disjoint connected groups of size a+1, a+1 a power of two,
and arrange each group contiguously in a balanced tree on a power
of two groups. All paths pay at least log₂(number of groups)/(a+1)
before the first real split with the default code. Here one can
simply solve the original components locally. The unresolved issue
is bypassing long stretches of this kind when the components only
appear after unknown cuts.

[PathToll.lean](../../LinearMatroid/PathToll.lean) verifies the pruning
budget, survival of affordable paths and frontier accounting. Use
a common denominator for tolls and represent a many-way split by one
paid step followed by free forks. The graph coding, comparison and
probability arguments above are written proofs.

The [finite check](../../tools/check_path_toll.py) covers every forward
bipartite graph on five ranked labels and every ordered binary rank
tree on them, with three caps and five budgets. It checks the cost,
active component identity, separation and frontier connectivity
in 78,540 cases.
