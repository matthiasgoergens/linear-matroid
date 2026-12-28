# Arbitrary dependence inside independent blocks

[Two-pass cut covers](CUT_COVER.md) allow a hidden partition
with a charge for its shared information with the order.

**Update.** [Random suborder cuts](SUBORDER_CUT.md) recover this
bound by measuring shared information directly on the order prior.

**Update.** [Graph neighbourhoods](GRAPH_ANCHORS.md) allow overlapping
dependencies and give a separation even on paths.

Fix any known partition of the labels into blocks of size at most b.
In a reference model draw a vector of keys independently for each
block. Its coordinates can have **any joint law**. Assume atomless
marginals and almost surely strict orders, as usual after tie breaking.
No contiguity of blocks in weight order is required.

**Theorem (written proof).** On every matroid there is a deterministic
comparison tree correct on all orders with expected O_b(n) comparisons
under this model. More generally, for any joint law of the actual order
Π and a finite latent variable Z, and block reference order laws Q_z
with the same known partition, the bound is

    O_b(n + I(Z ; Π) + E_z D(P(Π | z) || Q_z)).                 (1)

All information is in bits. Only the comparisons cost anything.
The algorithm knows the laws but sees neither Z nor numerical keys.

This strictly extends the [hidden product bound](ANCHOR_INFORMATION.md).
Take m independent uniform keys U_i on (0,1), and let the two keys of
block i be U_i and 1+U_i. The first and second halves are copies of
the same random permutation σ. For any hidden variable Z and any
individual-key product references, the conditional divergence given
z is at least H(σ | Z=z). Indeed the two suborders are independent
under the reference. Project onto them and use that divergence to a
product is at least mutual information. Adding I(Z ; Π) costs at least
log₂(m!) overall. The new theorem costs O(m), even for matroids whose
exchanges cross the two halves. This separates sufficient bounds,
not lower bounds on algorithms. The same argument works for uniformly
shuffled contiguous pairs with fixed internal orders.

## 1. Certify by moving a block together

We modify [the pilot algorithm](ANCHOR_INFORMATION.md#2-a-pilot-sample-and-a-frozen-batch).
Sort inside every block first and retain these orders. In each stage
use a fresh chain. **Forget point status after each stage.** Old
points still active are queried again like all other labels. This
avoids an expensive merge with a hidden point. Previous public
observations still enter posterior calculations.

Use the same heavy singleton groups and light groups, using the
reference marginal of each key to score gaps. Keep the same random
prefix of T pilots for the frozen batch and all reports for later
posteriors. Promote heavy hits in gaps with at most 4k such hits,
k = d^(−4), sorting them inside their gaps. Fresh anchors and
promotions are the points. All other labels have open brackets.

Tighten each bracket to respect the sorted order in its active block.
The earliest possible position uses the latest lower boundary up to
and including this label, including earlier point keys. Place a formal
slot just after that boundary. Symmetrically use the earliest upper
boundary in the suffix and place a slot just before it. Points keep
their positions. Break coincident slots by block ID, then within-block
order. Both completions L,R respect the block orders and enclose each
true position. Use slots infinitesimally close to their bounding points,
so deleting other blocks from the placements cannot change relative
orders between the blocks left, provided the chain boundaries remain.

For label i let C be its active block and P the earlier members of C.
At an outside placement A write f_i(A,t) for its greedy bit with P
and all outside labels earlier than t as predecessors. Its guaranteed
lower and upper bits are f_i(L,r_i) and f_i(R,l_i) by predecessor
inclusion. Fix equalities by contraction and deletion. Exactly as
in the [rank cancellation identity](PRODUCT_EXACT.md#1-certifying-decisions-with-intervals),
the number of undecided labels is the sum over i of the two charges

    f_i(L,l_i) − f_i(L,r_i),     f_i(R,l_i) − f_i(R,r_i).

Indeed f_i(L,l_i) and f_i(R,r_i) are genuine greedy bits at the
respective completions. We need no simultaneous realisation of the
other tests. Only nonpoints can contribute.

## 2. An interface of at most b outside labels

Work in the current minor M. Fix one completion A, and put U = E − C
in this minor. Take two greedy answers on U in its induced order,
first deleting C, then contracting C. The latter is contained in
the former. Their difference J_C has size

    λ(C) = r(U) + r(C) − r(E) ≤ b.

Here is the useful property. In **every** scan on U that contracts
some subset of C and deletes the rest, all decisions off J_C agree
with the original full completion basis on U. Indeed all predecessor
sets are sandwiched between the two extreme tests. This holds also
for the original scan with C interleaved. See [the width identity](../../LinearMatroid/LocalOrder.lean)
and [the stability lemma](../../LinearMatroid/BlockAnchor.lean).

For a charged i, run these two scans on U, deleting the rest of C.

* Contract P.
* Contract P and i.

The first answer loses exactly one label y in the second scan.
It is the threshold of i. At an outside prefix S, the difference
of the ranks of S with and without i over P starts at one and drops
to zero when i is spanned. This happens between the two slots of
i because there is a charge. Subtract successive prefix ranks to
obtain the assertion about y. [Lean](../../LinearMatroid/BlockAnchor.lean)
checks the local pivot equivalence.

**Hiding other blocks.** Suppose H is a union of other active blocks
missing J_C. We are given the full completion basis and the outside
order with H omitted. Contract the winners in H and delete its losers
in both scans. Both optima respect these decisions, so their remaining
answers are precisely their projections. Their difference still
reveals y. In particular its position relative to any retained chain
of anchors is known. This argument uses the same fixed orientation
for the completion basis and the two scans.

## 3. Choosing which blocks to hide

Use the constants

    R = 4096 b,     m_1 = 2^24 b³,     m_{j+1} = R m_j,
    γ = 1/m_1,      d = 2^(−m_j),      T = ceil(γs + nd),

where s is the current active count. Stop and sort before the first
stage with m_j ≥ log₂ n. As in the earlier proof a stage costs
O(m_j(s+T)). Let B count exceptional charges and W the remaining
charges, both weighted by their stage m_j.

Keep the two exceptions from [the pilot analysis](ANCHOR_INFORMATION.md#3-few-heavy-hits-are-crowded),
crowded heavy hits and excessive light hits (actual marginal mass
above √d). That analysis uses only marginal grids, the joint target
posterior and information about Z and anchor bins. No independence
under the target is needed. Also except every charge in a block
containing a fresh prefix anchor. With u such anchors this adds
at most 2bu charges and E[u | stage entry] ≤ dT. Consequently

    E B = O_b(n + I(Z ; Π)).

For each block choose one of its last nonexceptional charges. Its
weight pays at least 1/(4b) of all nonexceptional weight in that
block by geometric growth. For each stage separately draw an arc
from each chosen block C to every other chosen block at that stage
meeting J_C for its chosen orientation. There are at most b outgoing
arcs per vertex. Every induced subgraph has average undirected degree
at most 2b. Removing low-degree vertices and colouring in reverse
gives 2b+1 colours. Keep a heaviest colour per stage.

Call the kept blocks saved and their chosen labels the targets. The
total weight V of targets satisfies

    V ≥ W / (4b(2b+1)) ≥ W / (12b²).

For any target the **other** blocks saved at its stage may now be
hidden by Section 2. We send both completion bases so the chosen
orientations can differ.

## 4. A message that permits simultaneous recovery

Lift the target to numeric block keys given Z and the order as in
[the individual-key proof](ANCHOR_INFORMATION.md). Fix Z and the
independent algorithm tape. We describe a prefix message. Send
within-block orders, the saved schedule (one unary stage per saved
block, with a flag, target ID within block and direction), and stage
sizes. These cost O_b(n) plus at most V/1024. Send all pilot reports
as before and both completion bases, plus one crowded flag per chain
gap. The flags are needed because a target's blockmates might themselves
be heavy hits.

Initially expose the keys of all unsaved blocks. At a stage, call
blocks saved here current and those saved afterwards future. Only
current and future blocks are still hidden. Send the following.

1. For each active member of a future block, its frozen group or
   anchor status, and for a promoted point its rank in the sorted
   promotions of its gap both with and without current blocks. Each
   rank is at most 4k. These and the group and status fit in 16m
   bits per member, m = m_j. Over earlier stages this costs at most
   16bV/(R−1) ≤ V/128.
2. For each prefix anchor send its rank among exposed keys before
   and after exposing current blocks, as two nondecreasing lists
   of counts of strictly smaller keys. Also send the nondecreasing
   list of its bin numbers in the overlaid marginal grid of spacing
   d/8. These three lists are short in expectation as shown below.

Pilot reports determine the chain by ID even if its numeric keys
are hidden. No current block contains an anchor. Before exposing
the current blocks we can reproduce all exposed labels' frozen
groups from the first rank list. The crowd flags give their promotions.
Within each gap, merge exposed promotions in known order with future
promotions by their sent ranks omitting current blocks. Thus the
order of all points except those in current blocks is known relative
to the full chain. We can tighten brackets and construct formal
positions on all noncurrent blocks, because tightening is internal
to each block. This needs no positions of any current promotions.

For each target i in C, the sent completion basis now lets us run
Section 2 with H all other current blocks. The target's own block
is absent from both outside scans. Its earlier members P are known
by the sent block order. Recover y and locate it among the anchors.
Its formal position must be inside the target's **original** frozen
light bracket, since it separates its tightened slots. A point
anchor at a bracket boundary cannot lie between those slots. Hence
there is at most one possible group for the target.

Round this group's boundaries outwards using the sent bins. Reject
if the resulting marginal mass exceeds √d + d/4. Each valid message
thus forces one key in each current block into a specific interval
of probability ≤ 2^(−m/3) under its reference marginal. The intervals
are determined before exposing any current key. Under the reference,
different blocks are independent. Integrate over all current vectors
subject to these tests, then expose them. The second anchor rank
list and full promotion ranks now permit replay of the entire frozen
batch and all public decisions. Continue chronologically.

As in the [original decoding proof](ANCHOR_INFORMATION.md#5-many-small-brackets-cost-divergence),
this is iterated integration with the message fixed. We drop any
other constraints on the vectors, including their sent internal
orders, when bounding the probability. We never condition reference
independence on the message. Its probability is at most 2^(−V/3).

## 5. Accounting

For u anchors a monotone list over N = O(n/d) possible values takes
ceil(log₂ binom(N+u,u)) bits by enumeration. Send u explicitly or
infer it from the pilot reports. By concavity and E[u | entry] ≤ dT
each list costs O(1 + mdT) bits in expectation, using T ≥ nd.
These costs sum to O(n). The same bound covers smaller rank alphabets.
All parsing lengths follow from the schedule, explicit sizes, pilot
reports and fixed-width fields. If active IDs are needed to parse
a field, send also the active mask relative to the preceding active
list, one bit per active label per stage.

Put A = Σ_j m_j s_j. The rank cancellation gives A ≤ m_1 n + R(W+B).
Including the optional masks, two bases and crowd flags uses at most
5s bits per stage for s ≥ 1. The T reports cost at most 2γA + O(n)
in total. Hence the expected message length is at most

    O_b(n) + E[V/64 + (7/m_1) A].

The mean conditional divergence D in (1) is at least E[V/3] minus
this length, by data processing to the message and prefix coding.
Since 7R/m_1 < 1/(500b²), the coefficient of E W left after
substitution is positive. Thus E W = O_b(n+D+E B). This pays for
all stages and the final sort. Fix the random tape by averaging.
All decisions remain correct on every strict order.

The Lean files linked above verify the outside interface and pivot
identities. [Finite checks](../../scripts/check_block_anchor.py) test the decoder
on all orders for four six-column binary examples. The block algorithm, simultaneous decoder and information
bounds are mathematical proofs. The partition is common to the
reference components. Allowing arbitrary unknown partitions or
unbounded blocks at a universal constant remains open.
