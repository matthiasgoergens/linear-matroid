# Overlapping neighbourhoods suffice for exact basis selection

[Charging streams separately](STREAM_REPLAY.md) replaces dependence on maximum degree by a near-log-star dependence on fractional chromatic number.

Let a known undirected graph on the labels have closed neighbourhoods
N[i] of size at most b. In the reference law require only that

    X_i is independent of the vector (X_j : j outside N[i]).

This is independence from a whole vector, stronger than pairwise
independence alone. Weights may be dependent across each graph edge.
Use atomless marginals and strict orders.

**Theorem (written proof).** For any matroid a deterministic comparison
tree correct on every order uses expected O_b(n) comparisons under
this law. More generally, with any target order Π, finite hidden Z
and reference order laws Q_z satisfying this condition with the
same graph, the expected bound is

    O_b(n + I(Z ; Π) + E_z D(P(Π | z) || Q_z)).

All information is in bits. Only weight comparisons cost anything.
The tree may depend on all the laws. It receives neither the hidden
component nor numeric weights. The constant depends on b.

The graph can be connected. For example, independent random inputs
can feed overlapping local functions. Join two outputs when they
share an input. The bound applies when each output shares inputs
with only a bounded number of others.

## A separation even on a path

Give each edge of an n-vertex path a fresh independent uniform
variable in (0,1). Each vertex independently selects a uniformly
random incident edge and uses its variable, adding one at odd
vertices. The even and odd lists are individually uniform in their
relative orders. Neighbours can share an underlying key, and the
theorem applies with b = 3.

For **every** fixed partition into blocks of size at most a constant
c, the [block information bound](BLOCK_ANCHORS.md) costs Ω_c(n log n),
even with arbitrary hidden components. Indeed at least n/c−1 path
edges cross blocks. Colour whole blocks red or blue to cut at least
half of those edges, then retain a matching of linear size. Keep
only the majority parity of the red endpoints of this matching,
breaking ties deterministically. This loses at most another factor
two. All retained red endpoints now have the same additive shift,
and all blue endpoints have the opposite shift. This restriction
fixes the mixed-parity error identified in the ninth audit on
`wild-labels` (53cdc79). Let S
mark which matching edges were selected by both endpoints. These
events are independent with probabilities at least 1/4. Given S,
the two lists of marked endpoints, one per colour, have identical
relative orders by edge identity, uniform on |S|! permutations.

For the information calculation first augment the latent variable
Z by S. This raises the sum of mutual information and conditional
divergence to the old block references by at most 2H(S) = O(n),
by the chain rule. Given z and S, the references make the two
suborders independent because the colours use disjoint blocks.
Projecting the divergence onto the two suborders therefore costs
at least H(σ | Z,S), where σ denotes their common permutation under
the target. Also I(Z,S ; Π) ≥ I(Z ; σ | S). The sum is at least
E log₂(|S|!) = Ω_c(n log n). This separates the bounds, not the
complexity of solving two different matroids.

## 1. Where the block proof needs changing

Use the same [pilot and frozen searches](ANCHOR_INFORMATION.md#2-a-pilot-sample-and-a-frozen-batch)
and [fresh stages](BLOCK_ANCHORS.md#1-certify-by-moving-a-block-together).
Precompare every graph edge. At each stage the prefix anchors and
sorted promotions form one chain of points. Other labels get open
brackets. Forget point status at stage end but keep the public
history. The active minor contracts certified winners and deletes
certified losers.

To charge a label i to its reference marginal, the decoder must
avoid seeing its neighbours' keys. Simply imposing all known order
relations creates a problem. The lower endpoint of a single bracket
can determine positions arbitrarily far along directed paths. We
track the **source** of each propagated endpoint. An endpoint that
affects too many positions can be near only a few target labels.

## 2. Two completions from the oriented graph

Work on active vertices with edges oriented from earlier to later
actual key. Each nonpoint gets a distinct raw left slot just inside
its lower boundary, before all real interior keys, and a distinct
raw right slot just inside its upper boundary, after all interior
keys. Tie slots by ID. A point uses its actual position for both.

For L propagate the greatest raw left slot of all ancestors, including
self. Each vertex records either itself or one immediate predecessor
from which the maximum arrived. Following these pointers gives the
source. The members with one source occupy a consecutive group at
its slot. Sort groups of size at most K by real comparisons. For
larger groups use a public topological order of their induced graph.
For a point source the point itself stays fixed and its other group
members are immediately after it, before any distinct later raw
slot. This is possible since the source reaches every member along
a path within the group. A point can never inherit another source,
since every strict ancestor has smaller actual key.

Make R by reversing the order and repeating with right slots. Use
disjoint infinitesimal slots for all tie refinements. In the original
direction each label has positions l_i ≤ X_i ≤ r_i. Both completions
respect every oriented edge. Each nonpoint's positions remain inside
its original open bracket. The pointer forests and the permutations
of small groups cost O_b(s) bits and O_b(s) comparisons per stage
for fixed K = K(b) and s active labels.

## 3. The local test needs only a one-sided guarantee

Describe L. Use the active closed neighbourhood N of i. If a member
of N is the source of a group larger than K, call this test exceptional
and use C_i = {i}. Otherwise use

    C_i = N ∪ {y : source_L(y) ∈ N}.

Then |C_i| ≤ h = b(K+1). At most bs/K tests are exceptional per
orientation, since there are at most s/K large sources. Each vertex
belongs to at most 2b sets C_i, by symmetry of neighbourhoods.

**Claim.** Within C_i every true predecessor of i is also an L
predecessor of i. For neighbours the direct comparison suffices.
Otherwise take a true predecessor y with source j in N. Then j
is no later than y, so j is strictly before i. Its raw left slot
propagates to i or is dominated by i's propagated slot. In the
strict case y precedes i in L. In the equality case i and y share
a source and the group was sorted, proving the claim.

Let P_i be the L predecessors within C_i. Freeze this set and vary
only the external cutoff t. Write f_i(t) for the rank increment of
i over P_i and all labels outside C_i earlier than t in L. Thus
f_i(l_i) is the L greedy bit. Moreover f_i(r_i) is a lower bound
on the actual bit. Indeed all true predecessors are present at this
test, even though some extra labels in P_i might actually be later.
The claim is automatic for singleton fallback. [Lean](../../LinearMatroid/GraphAnchor.lean)
checks the inherited comparison and the rank implication.

In R the analogous set can be different. Within it every R predecessor
of i is a true predecessor. Freeze these R predecessors and write
g_i(t) for the corresponding increment over outside R positions.
Then g_i(r_i) is the R greedy bit and g_i(l_i) bounds the actual
bit from above. Therefore the number of bits undecided by the two
tests is exactly

    Σ_i (f_i(l_i) − f_i(r_i)) + Σ_i (g_i(l_i) − g_i(r_i)).

The two completion ranks cancel. Both terms are nonnegative, and
points contribute zero.

## 4. Save separated targets

Use the scales and constants specified below. As before call crowded
heavy hits and excessive light hits exceptional. Also except the
large-source fallback tests and every charge whose closed neighbourhood
contains a prefix anchor. Let B and W count exceptional and remaining
charges respectively, weighted by the stage m.

For each label take a last nonexceptional charge if one exists.
This retains weight at least W/4 by geometric growth. At each stage
keep the heavier orientation, retaining at least W/8 overall.

Construct a conflict graph on the retained targets. First join any
two at distance at most two in the **original** graph, even across
stages. For each target i use its chosen completion in its stage.
The outside interface J_i for C_i consists of labels changing
membership between deleting and contracting C_i. It has size at
most h by the [rank width identity](../../LinearMatroid/LocalOrder.lean).
Draw an arc i → j in that stage whenever C_j meets C_i or J_i.
There are at most 4bh such outgoing arcs by the overlap bound.
Every induced conflict graph has average degree at most b² + 8bh.
By greedy colouring in reverse degeneracy order a heaviest colour
saves targets of total weight

    V ≥ W/F,       F = 8(1 + b² + 8bh).

Hide the raw keys of the **original closed neighbourhoods** of
saved targets. These are disjoint across stages. We hide at most
b keys per target, even if its propagated group is much larger.

## 5. Recovering the gaps without the neighbourhoods

Use the [block message](BLOCK_ANCHORS.md#4-a-message-that-permits-simultaneous-recovery)
with the following explicit changes.

* Send edge outcomes instead of within-block orders. Give target
  labels, chosen stages in unary and orientations. Each target also
  sends the subset P_i in its C_i (or the R analogue) using at most
  h bits. The initial graph determines which keys to hide.
* In each stage send the two pointer forests and small group orders.
  Send both completion bases, crowded flags, pilot reports and
  active masks as before. For each future hidden neighbourhood send
  its active members' frozen groups and promotion ranks both including
  and omitting the currently hidden neighbourhoods. Retain the two
  monotone anchor rank lists and the overlaid grid bin list.
* Expose initially all keys outside the saved neighbourhoods. Before
  revealing the current neighbourhoods the two lists of promotion
  ranks and the first anchor rank list give the order of all points
  outside current neighbourhoods relative to the chain, exactly as
  in the block proof. No current neighbourhood contains a prefix
  anchor. For the chosen direction omit the union of the current
  C_i. Every remaining placement has its raw source outside the
  current neighbourhoods, by definition of C_i. Its slot relative
  to the chain and other remaining placements is therefore known
  from the reports, exposed keys, pointers and tie orders. A large
  group's tie order is public from its membership and the edge bits.

For target i the [outside decoder](BLOCK_ANCHORS.md#2-an-interface-of-at-most-b-outside-labels)
now applies. In two outside scans contract P_i and then P_i plus i,
deleting the rest of C_i. The removed **other** current C_j are
disjoint from C_i and avoid J_i, so fix their statuses to the sent
completion basis in both scans. The difference reveals the outside
threshold. It lies between the propagated slots of i, hence in just
one possible original frozen group. Round its endpoints outwards
using the sent bins. Reject if the mass exceeds √d + d/4, leaving
a necessary marginal event of probability at most 2^(−m/3).
After exposure use the second rank list and full promotion ranks to
replay all decisions.

**Why multiplication still works.** Fix the message, Z and random
tape. Current targets are mutually nonadjacent and none is adjacent
to any already exposed label. Their joint reference law given the
exposed vector is the product of their marginals. Indeed peel off
one target at a time using independence from the entire vector of
nonneighbours. Thus the necessary tests just identified multiply.
Expose the whole current neighbourhoods for the next step, ignoring
any other message constraints in the probability bound. Equivalently
apply iterated conditioning to the successive necessary events,
each measurable after the corresponding exposure. We never require
independence between two entire neighbourhoods. The fixed message
has reference probability at most 2^(−V/3).

## 6. Choosing constants without a circular dependence

Write A = Σ_j m_j s_j. Choose the integer scale ratio R = 4096 b,
then K = 16bR. These determine h and F. Let m_1 be a sufficiently
large integer depending only on b and take γ = 1/m_1. As before
stop before m_j ≥ log₂ n and sort. Set

    L₀ = n + I(Z ; Π),     D = E_z D(P(Π | z) || Q_z).

The [pilot bounds](ANCHOR_INFORMATION.md#4-learning-hidden-anchor-positions)
are unchanged since they use only the reference marginal grids and
public transcript. Anchor neighbourhoods add at most 2bu charges for
u prefix anchors with conditional mean at most dT. The only new
nonsummable exception is the large-source term. Therefore

    E B ≤ O_b(L₀) + (2b/K) E A,
    A ≤ m_1 n + R(W+B),       E A ≤ O_b(L₀) + 2R E W.

The last step uses 2bR/K ≤ 1/2. It is important to absorb this term
**before** thinning the targets in the information estimate.

The [same monotone lists](BLOCK_ANCHORS.md#5-accounting) cost O(n)
in expectation. Earlier reports for future hidden neighbourhoods cost
at most 16bV/(R−1). The unary schedule costs O_b(n) + V/1024 for
m_1 ≥ 1024. All per-stage metadata apart from pilot reports costs
at most c_b s bits for a constant fixed once K is chosen. Thus

    E length ≤ O_b(n) + E[V/64 + (c_b + 2) A/m_1].

By data processing D ≥ E[V/3 − length]. Choose m_1 so that
2R(c_b + 2)/m_1 ≤ 1/(8F). Substitution gives E W = O_b(L₀ + D).
This pays for A and the final sort. Fix a tape by averaging. The
bound concerns comparisons only.

[Finite checks](../../scripts/check_graph_anchor.py) test both orientations on
random connected graphs and binary matroids. The Lean lemmas above
and in [BlockAnchor](../../LinearMatroid/BlockAnchor.lean) cover the local
rank and threshold steps. The full algorithm and information proof
remain written arguments. The common graph and bounded neighbourhood
size are hypotheses. Arbitrary order priors are still open.
