# One description for a hierarchy of ordered and unordered cuts

**Update.** [Recursive packets](../packets/PACKET_TREE.md) show the combined
bill cannot always be linear, even with optimal choices at all levels.

A hidden interval need not be the last place we use advice.
After an unordered split, each summand can have its **own** hidden
intervals. They can interleave arbitrarily across summands. We never
have to encode that interleaving or reconstruct the hidden tree.

All weights have a strict order, using public IDs to break ties.
Consider any tree T rooted at the input matroid. Internal nodes use
two or more nonempty children and either of the following rules.

* **Ordered.** Partition the node's actual order into consecutive
  intervals. Each child contracts all earlier intervals and deletes
  all later ones.
* **Unordered.** Split the node as a direct sum. Children are the
  summands with the induced orders.

A leaf can be arbitrary. Let V(T) be the sum of the sizes of the
ordered internal nodes. Let J(T) be the sum of the [weighted gap
scores](../pivots/CHECKPOINT.md) in the leaves, with independent measures for
each component. A fixed minor-closed class with a linear comparison
solver can be exempted as there.

**Theorem.** For any known subprobability weights w on trees, one
always correct randomised algorithm uses expected

    O(n + log₂(1/w(T)) + V(T) + J(T))

comparisons to find a minimum basis, simultaneously for every valid
T of positive mass on each input. Equivalently the prior bound uses
H(T) and the expected volumes and scores. Only comparisons cost
anything. The gap measures can depend on the full input for free.

In particular it suffices to have a linear description, bounded
**average** number of ordered nodes on a label's path, and linear
total leaf score. There is no bound on fanout. The description can
use [rank forecasts](../pivots/FORECAST_CODE.md) at ordered nodes and request
the canonical components at unordered nodes, with no need to name
the components separately. Fix a public order for encoding siblings.
Consecutive ordered levels may always be flattened.

## Why actual cuts respect the hidden tree

Write G for the true greedy basis. This is proof data only. For a
label set S define

    N(S) = (M / (G − S)) restricted to S.

Every node in the hidden tree, and every subproblem made by the
algorithm below, has exactly this matroid and greedy answer G ∩ S.
Indeed the claim holds at the root and canonical projections compose
on nested sets. A direct summand ignores contractions and deletions
elsewhere. For an interval, the earlier greedy winners span the full
earlier prefix. The later winners add their full cardinality in rank
even over the prefix through the interval, since greedy took them.
By diminishing returns they add that same amount on every subset.
So contracting them has no effect within the interval. The usual
greedy prefix test gives the claimed answer.

Equivalently the fundamental exchange graph at G restricts by induced
subgraphs. For b in G ∩ S and x in S − G, a local swap is feasible
exactly if adjoining G − S gives a global basis after the swap.
The graph components are the matroid components. Indeed no exchange
crosses a direct sum. Conversely, each graph component is spanned
by its basis labels, since it contains every fundamental circuit of
its outsiders. The ranks therefore add up.

In particular if an actual connected subproblem S is contained in
a hidden node, it cannot meet two children of an unordered split
there. This is also immediate by projecting that direct sum onto S.
It holds even after many intervening actual cuts.

## Which partition does the insertion routine use?

Prove the prior bound. First split every actual subproblem into
connected components. Solve singletons and recognised cheap cases
directly. At the start of a remaining call on S, the algorithm knows
S. For each possible hidden tree in the posterior separately:

1. Descend while all of S lies in one child.
2. At a leaf propose the one-block partition of S.
3. Otherwise the stopping node is ordered by the projection argument.
   Propose its children intersected with S, omitting empty sets.

These are consecutive partitions in every compatible realisation.
The random proposal is a function of the *same* T and the current
history. Freeze this rule for this call, including all cancellations.
Use one [bracket phase](../pivots/BRACKET.md) from an empty chain, with the
posterior updated after every answer. Cut anchors become singletons.
In each open piece split components, then solve cheap cases or take
one exact median step per remaining component as in
[weighted checkpoints](../pivots/CHECKPOINT.md). Recurse on both sides.
The algorithm never has to decide which type of node was reached.

Let W be expected total call size. Stale attempts and insertion
trials cost O(W + H(T)) comparisons over the whole recursion. In
particular every informative comparison buys a constant amount
of information about T conditional on the history. Recomputing a
different projected proposal at a child does not restart that bill.
All other steps cost O(W) in expectation. Use a full sort on a
zero-support answer.

For the realised tree, divide visits passed to new calls into three
types, charging a child only for its own labels.

* At an ordered stopping node a piece meeting several proposed
  children is mixed. Their total expected mass is at most W/5
  by the two-piece bracket estimate before assigning deferred labels.
* A piece inside one child at an ordered stopping node passes all
  its labels strictly below that node. Each label can pay for this
  at most once per ordered ancestor, hence at most V(T) in total
  on the input.
* At a leaf all descendants remain there. The first median buffers
  in each leaf component have disjoint label sets, possibly at
  different recursion depths. Every still-active label retains its
  original spanning witness, because interval cuts truncate its
  prefix scan and other summands do not affect it. The one-gap
  halving proof therefore bounds these visits by 4n + 2J(T).

Thus W ≤ n + W/5 + E[V(T) + 4n + 2J(T)]. For the pointwise result
choose a tree minimising the indicated bill on each order, adding a
full-support fallback with one extra bit. Use the coding inequality
and finite minimax as in the bracket proof. This is an existence
result for comparison trees.

## Why a second ordered level matters

The [one-level score](../pivots/CHECKPOINT.md), even minimised over all gap
measures and exempting any fixed proper minor-closed class F, can
cost Ω(n log log n) here. The hierarchical bill is O(n).

Take an integer b growing to infinity and t = 2^(b²). Choose a fixed
balanced two-basis gadget having a minor outside F, for instance by
the [inner padding construction](../lower-bounds/SHUFFLE_BARRIER.md). Form a packet
core from this gadget and b disjoint private parallel pairs. Pad the
core by two free coextensions C and two free extensions D. Use
C first, the core next with each private pair consecutive, then D.
The padded packet is connected by the padding connectivity bound,
is still the union of two bases, and has size Θ(b). Use t labelled
copies as a direct sum and uniformly shuffle their packet order.
Optionally add the outer padding of the earlier construction,
with cheap and expensive labels at the two ends. This makes the
entire matroid linearly connected and allows arbitrarily small fixed
relative prefix excess. Either way n = Θ(tb).

Take any single consecutive partition A and let U be its number of
uncut packets. In each interval minor containing a whole packet,
the packet is itself a connected interval minor. Thus all its labels
lie in one component, and that component cannot be exempt. Each of
the b private pairs retains its mutual witness, since that transition
already happens in the two-label interval. Its gap in the component
order is distinct from the other private gaps. Their masses sum to
at most one. By convexity of minus log, each uncut packet contributes
at least 2b log₂ b to J(A), even if components contain other packets.

The positions of all split packets are identified by A as in the
[shuffle argument](../lower-bounds/SHUFFLE_BARRIER.md). The conditional shuffle
entropy is at most E[U] log₂ t. If E[U] ≥ t/2 the score is already
Ω(tb log b). Otherwise H(A) ≥ log₂(t!) − (t/2)log₂ t = Ω(tb²).
This applies to random A too. Hence H(A) + E J(A) = Ω(n log log n).

In the hierarchy use the outer padding cut, if present, then split
the middle into packets **without ordering them**. Inside each packet
cut off its two padding ends. The core splits into bounded components.
The same tree works for every shuffle, V ≤ 2n, and J = O(n). Orders
within cores may vary subject to pair adjacency for the lower bound.
This separation concerns sufficient bounds, not comparison lower
bounds for the underlying optimisation problem.

[Lean](../../LinearMatroid/HiddenHierarchy.lean) checks the interval rank
identity from the span and late-rank conditions, the swap set identity,
connected containment and the volume accounting. The construction,
information argument and lower bound above are written proofs.
