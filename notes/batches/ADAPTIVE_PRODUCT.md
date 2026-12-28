# Adaptive submodular requests on independent nonidentical keys

[Hidden cuts](ADAPTIVE_CUT.md) give another proof and extend the bound to dependent keys.

Let n real keys be independent with arbitrary known atomless laws.
A client makes any finite sequence of submodular greedy requests on
these keys, choosing each request after seeing the preceding answers.
This includes asking for optimum bases of different matroids and
allows the use of a different minor at each step. The solver sees
only comparisons. The client sees the answers and no private probes.

**Theorem.** The entire interaction takes

    O(n + H(T))

expected comparisons, where T describes the requests and answers.
A fixed deterministic client need only encode its answers. The solver
may be designed for the law and client, and is correct on every
strict order. We use finite conversations with finite support.
Structural work can be very expensive. A public program with hidden
input-dependent parameters is also allowed if T specifies the
realised requests. All logs are binary.

[Uniform shuffles](ADAPTIVE_SHUFFLE.md) gave a prior-independent
solver with an extra entropy deficit. That deficit can be Θ(n log n)
even for independent keys. The obstacle is how to reuse work when
different labels need different comparison scales and the intervals
overlap. We use the [two-key witness](INTERVAL_WITNESS.md).

## 1. A chain with cheap promotions

For each scale m = 16,32,64,… below log₂ n use the construction
of [independent anchors](../entropy/PRODUCT_EXACT.md#2-make-a-sparse-chain-at-scale-m)
on the original labels, with d = 2^(−m), M = d^(−10), q = d^(−4).
At the next scale use a terminal promotion for every remaining key.
Small n can go directly to this terminal step. Here are the properties
used from that construction.

* At most n/(Md) disjoint witness groups of size q supply one
  candidate each. A sorted subchain survives cancellation, retaining
  its public indices. Finding it costs O(mnd⁵) comparisons. The
  surviving IDs indexed by group can be described in O(mnd⁹)
  bits including flags for absences.
* For each key i a public list of at most 8/d marked indices
  including sentinels defines an O(m) comparison search among
  surviving marks. The resulting open gap is its bracket. Some
  reports trigger promotion, determined by indices alone. They are
  gaps between **consecutive original indices** of this scale, and
  each such gap can trigger at most 2M different keys. Indeed only
  the laws heavy in one of the two adjacent elementary intervals
  qualify, at most M per interval.
* Except on an event of probability O(d) for each i, every
  nonpromoting bracket for i has mass at most 4d under i's own
  law. The event needed here is simply that all its marked anchors
  survived in their intended elementary intervals. The candidate
  error and cancellation bound applies unconditionally, even for
  witness keys.

Prepare **all** scale chains in advance and merge them into one
initial point chain. Repeated IDs are identified. Merging a sorted
batch of a ≤ nd⁹ entries into at most n points costs
O(a log₂(2+n/a)) comparisons, by searching forward exponentially
from the preceding insertion and summing by concavity. These costs
and construction costs sum to O(n). Call the survivor ID description
A. It uses O(n) bits and does not need to specify how the chains
interleave.

A promotion attempt at scale m performs the marked search and,
if triggered, inserts the key into the current point chain. Already
known points never have to try. The posted price is O(m). To see
the amortised bound, inside a triggering gap containing g points
at the end of all insertions, binary insertion takes at most

    O(m + g/M²)

comparisons since log₂ M = 10m. At most 2M insertions use that gap
at this scale. The gaps are disjoint, so the excess across them
is O(n/M). Sum over scales. At the terminal scale always promote
by ordinary binary insertion at cost O(m). Thus the overhead in
the witness reduction is O(n). All brackets used by the proof may
be taken from the initial chains alone.

## 2. Two passes through the answer graph

From T form the union of the directed need relations of all
requests as in [the shuffle proof](ADAPTIVE_SHUFFLE.md#one-order-many-witnesses).
Every edge i → j goes from cheaper to dearer. Preserving the
edges preserves all answers. Indeed for a given request the tight
sets of its answer contain the empty and full sets and are closed
under union and intersection. Each principal ideal is the intersection
of tight sets containing its generator, hence tight. Every ideal
is their union and is tight too, so scanning any extension gives
the same increments. Adaptive choices therefore persist by induction.

We construct a record in hindsight. Initially all anchors are
points. Other keys use the following searches, with no dependence
on any promotion made by the actual solver.

1. **Upper pass.** For each nonpoint i with outgoing edges let v
   be the actual cheapest outgoing neighbour. Starting at the first
   scale, take the first bracket whose upper end Uᵢ is at most v's
   key. If promotion triggers first or at that scale, instead
   require a point. For points use their actual key as Uᵢ. With
   no outgoing edge use the top sentinel for a nonpoint.
2. **Lower pass.** Freeze the entire upper table. For each remaining
   nonpoint j with incoming edges take the maximum Vⱼ of the Uᵢ
   over incoming neighbours. Then Vⱼ is strictly below j, since
   equality with an upper anchor would make j an initial point.
   Take the first bracket whose lower end is at least Vⱼ, again
   requiring a point on promotion. With no incoming edge use the
   bottom sentinel.

Intersect the resulting bounds, keeping promoted keys as points.
A promotion in pass two only tightens the upper bound. The resulting
record certifies every edge, hence every answer. The two passes are
important. Merely excluding the actual neighbouring keys from each
bracket would still allow brackets to cross.

Write W₁,W₂ for the sums of successful scale parameters, counting
a required promotion as success and skipped searches as zero.
A scale and a report cost O(m) bits since there are O(2^m) marks.
Given A and these reports the solver can identify every bound
using its initial chain. The certificate entropy is therefore
O(n + E[W₁+W₂]). Required promotions can be reached by actually
trying successive scales, costing at most twice the successful
parameter in posted units, even when pass two asks for promotion.
It remains to bound the sums.

## 3. Charging the last unsuccessful scales

For either pass, a success after the first scale costs twice the
last failed scale m. Failures at which the good-mark event does
not hold contribute in expectation at most

    O(n Σ_m m 2^(−m)) = O(n).

Consider the remaining last failures. For each such key the target
of the search lies strictly inside its bracket. In the upper pass
this target is another key. In the lower pass it is an anchor or
a first-pass point. In both cases the bracket has reference mass
at most 4·2^(−m) and the target determines which gap it is.

In the upper pass select a subset of these failures of at least
one quarter of the total m weight such that no selected key's
target is selected. An independent fair cut retaining tails on
one side with heads on the other proves existence. In the lower
pass take all failures, since their targets use only first-pass
points and anchors. Let S be the selected keys and w their total
m weight.

Use the following message Z in a probability argument.

* Send T by an entropy code and send A. For pass two also send
  the upper-pass reports at cost O(n + W₁).
* Send S, and for pass one the multiplicities of the target IDs
  in unary. These determine the targets, since they simultaneously
  minimise the sum of target ranks over their known neighbour sets.
  Another assignment with the same multiplicities has the same
  sum and therefore cannot differ. In pass two the targets can be
  computed from the first-pass reports and keys outside S.
* For each selected key send its failed scale index j, starting
  at zero, in j+1 unary bits. This uses at most w/8 bits since
  m = 16·2^j.

Fix a possible message and freeze **all keys outside its specified
S** under the original independent law. Do not condition on the
message being true. All surviving anchors lie outside S and their
identities are supplied. Thus the target of each selected key is
known and so is the unique possible bracket containing that target.
If the data are incompatible or this bracket has too much mass
the message is impossible. Otherwise every selected key must land
in its specified bracket. Independence bounds the probability of
the message by

    ∏_{i in S} 4·2^(−mᵢ) ≤ 2^(−7w/8).

This holds also after averaging the frozen keys. In particular
we need no independence conditional on the answer, the surviving
anchors or the comparison transcript.

Consequently 7 E[w]/8 ≤ H(Z). The displayed code bounds H(Z) by
H(T) + O(n) + E[w]/8 in pass one, with an extra O(E W₁) in pass
two. Absorb and apply the estimate first to W₁ and then to W₂.
Both expectations are O(n + H(T)). The witness reduction now proves
the theorem.

## An application to many levels of dependent shuffles

Take a public tree on N leaves, suppress unary nodes and concatenate
the children at each node. Supply one or more lists of names. Each
name within a list has its own independent priority, with arbitrary
atomless distribution, independent also across lists. A node uses
a public subset of distinct names from one list for its children
and sorts them by that priority, optionally reversed. Fixed-order
nodes are allowed. A list may be reused at arbitrarily many nodes,
including ancestors of one another. As in the [single shuffle
application](ADAPTIVE_SHUFFLE.md#application-to-repeated-permutations-in-a-hierarchy),
require access to each within-list comparison from a leaf comparison.
It suffices that each pair occurs together at some node.

For **any** matroid on the leaves, exact optimisation takes O(N)
expected comparisons. Use all names as one set of virtual keys,
putting lists on disjoint ordered real intervals by strictly
increasing transformations. Cross-list comparisons are free.
There are at most 2N−2 used names. At a node request greedy
increments of the rank of unions of children in its incoming minor,
ignoring all other names. For reversed order on a set D of names
use f(D−S) − f(D) on S ⊆ D and negate the returned increments.
The [count reconstruction](../packets/PACKET_GREEDY.md#3-recover-a-child-minor-from-counts-alone)
determines all child minors. Traverse in public tree order.
The final leaf basis determines every count, hence all requests
and answers. Thus H(T) ≤ N even if individual conditional laws
of the next requested keys have become very far from product.
Off support switch to sorting if the simulated transcript has
no possible realisation. Verify the output in expected linear
comparisons and sort on failure.

## What this leaves open

The chain and report construction uses the individual key laws.
The small-box probability estimate uses independence and the
unconditional bad-mark estimate uses the product model too.
For arbitrary priors the witness reduction still applies if we
can provide cheap promotions and a short interval record. For one
matroid its answer alone already costs at most n bits.

The entropy, anchor composition and online algorithm are written
proofs. The linked witness and shuffle notes distinguish their Lean
lemmas from their remaining written arguments.
