# Only the actual input needs a small radius

[Recursive key compression](KEY_WINDOW.md) allows a constant window on ordinary inputs with a further requirement on repeated-key instances.

[Hidden predecessor sets](../packets/PACKET_MENU.md) allow proposals with mistakes
and many possible choices of witnesses per row.

[Marked frontiers](FRONT_EXACT.md) measure the worst independent
batch over **all** compatible orders. For the [unsorted anchor
predictor](../packets/UNSORTED_ANCHORS.md) we can drop that worst case.
We can also use many incomparable predecessors as evidence in place
of a single long chain.

Fix the actual cheap-first positions a, the transitive comparison
order P learned so far, and a positive integer k. Let f(y) be the
position of the kth latest label among y and its P-predecessors,
using zero if there are fewer than k. Positions start at one.
Strengthen P in the analysis by adding

    x → y whenever a(x) < f(y).

Call the resulting order U. It is transitive because f is nondecreasing
on P and f ≤ a. The actual order extends U. Let R be the largest
number of new winners relative to the **actual** greedy basis on
any extension of U. The algorithm knows neither U nor R.

**Theorem.** Sample m labels uniformly without replacement after
learning P. Give each y the position of its latest sampled weak
predecessor, default zero, with ties broken by a public extension
of P. For the greedy answer H at these proxy keys,

    E |H − G(a)| ≤ R + n exp(−mk/n).

Here and below set difference counts missed winners in one direction.
The two bases have the same size.

## Proof

Write b for the proxy keys before tie breaking. In the proof alone
correct them to c = max(b,f) pointwise. Both b and f are nondecreasing
along P by inclusion of weak predecessor sets. The corrected order
therefore extends P. It respects every additional arc as well since

    c(x) ≤ a(x) < f(y) ≤ c(y).

Its basis differs from the actual one by at most R winners. Now
lower c back to b. A label whose key stays fixed can only acquire
predecessors, so by diminishing returns it cannot be a new winner.
Each changed key thus costs at most one gain. A change at y requires
the sample to miss the last k weak predecessors of y, a fixed set
before sampling. Fewer than k predecessors means no change. Each
miss has probability at most (1−k/n)^m for k ≤ n. Sum and use the
triangle inequality. For k > n no corrections are needed.

The same deterministic argument works with **any** P-monotone
floor f ≤ a chosen before sampling. The error term can be replaced
by the sum, over positive floors, of the individual probabilities
of missing the weak predecessors at or above the floor.

## How to use this in a comparison algorithm

Write B = ⌈H log₂(2H)⌉ with H = 1 + log* n. It suffices on every
minor and every input to spend expected O(n) comparisons preparing
P such that for **some fixed constant** η > 0 and k = ⌈ηB⌉,

    E R ≤ n/200.

Take m = min(n,⌈6n/k⌉). When m = n the proxy is exact. Otherwise
the sampling error is below n/400. Use [grouped prediction](../general/GROUP_FUTURE.md)
on O(n/B) keys, splitting multiplicities at B and choosing its fixed
accuracy to add at most n/200 expected wrong membership bits. The
comparison cost including set maxima is expected O(n), with constants
allowed to depend on η. Even counting both sides of each basis
difference gives fewer than n/24 expected wrong bits. Apply
[prediction and repair](../repair/PREDICT.md). No check of the radius on the
actual input is needed. We lack the general preparation algorithm.

A simpler sufficient test is to draw the true basis exchange graph
and keep an edge from winner x to loser y only if

* x is not a P-predecessor of y, and
* fewer than k weak predecessors of y occur **strictly after** x
  in the actual order.

These are precisely the old exchange arcs left unguarded by U.
Every exchange reversed in an extension of U lies here. By
[improving cuts](../exchanges/IMPROVING_CUTS.md) with singleton blocks and the
actual basis as reference, R is at most the minimum vertex cover
size of this graph. In particular **a single comparison** placing
x before y removes its edge, and a comparison placing some z before
y can remove many other edges by importing z's entire downset.
This is a target for designing comparisons. Neither endpoint's true
membership is given to the algorithm.

## Relation to the old batch bound

In fact R ≤ (k−1)D, where D is the previous worst batch gain.
Take any extension v of U and assign each y the minimum actual
position t(y) over the suffix of v starting at y. We have

    f(y) ≤ t(y) ≤ a(y).

Indeed anything strictly below f(y) must precede y in v. The keys t
with ties broken by v realise v. Apply the [batch recurrence](../batches/BATCH_DISTANCE.md#a-label-can-move-more-than-once)
from a towards t, using v for ties throughout. If y is still above
its target after k−1 rounds there is a P-chain of k labels ending
there with all actual positions strictly above t(y). That contradicts
the definition of f(y). Each round is an independent batch. This
also covers k = 1, when U already specifies the true order.
Consequently the earlier O(n/B) target for expected D implies the
new target by choosing η sufficiently small.

The converse fails **pointwise**. Take r disjoint rank-one pairs
(Aᵢ,Bᵢ), two chains A₁,…,Aᵣ and B₁,…,Bᵣ, and just the additional
constraint Aₖ before B₁, closed transitively, with 1 ≤ k < r.
The actual order puts all A before all B. For i ≤ k the comparison
Aᵢ before Bᵢ is forced. For i > k at least k weak predecessors
of Bᵢ from its own chain lie strictly after Aᵢ. Thus U protects
every pair and R = 0. But another compatible order starts with
the first k A's then the first k B's, then interleaves Aᵢ,Bᵢ
for i > k. Independently advancing each such Bᵢ just past Aᵢ
gives D ≥ r−k. This example separates the preparation measures
on one input, not the complexity of solving pairs.

## Verification

[TrueWindow.lean](../../LinearMatroid/TrueWindow.lean) proves the corrected
order extends the guard relation, the deterministic prediction
inequality for arbitrary monotone floors, and monotonicity and the
witness count for the kth floor. The sampling average, radius
comparison, example and algorithmic reduction above are written proofs.
