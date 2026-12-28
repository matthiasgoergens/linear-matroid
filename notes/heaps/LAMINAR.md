# Offline selection under hierarchical quotas

**Direct implementation.** The [recursive Lean solver](DIRECT.md)
handles upper quotas as intervals with lower bound zero. Choose the
maximum feasible size with `largest` and pass it to `flat`. This route
uses at most 35n queries and supports arbitrary weak orders.

**Shared leaves.** [DAG quotas](DAG.md) gives a 35n algorithm for
compatible splits and a four-leaf counterexample for unrestricted overlaps.

**Earlier comparison bound.** Given n distinct labels and laminar capacity rules,
[FamilyRun.correct](../../LinearMatroid/FamilyRun.lean) proves that a deterministic
Lean program finds a maximum-weight basis with at most 65,536n comparisons.
Its compiler uses exhaustive search on the unweighted instance. The bound
counts only queries to the input comparison oracle. See the
[comparison model](../../FORMAL.md#comparison-model) for ties and signed weights.

**Which construction?** This note explains the rank-12 and rank-5 packet
algorithm. Its Lean theorem is [Family.packets](../../LinearMatroid/Family.lean)
with bound 12,585,600n. The 65,536n proof in the same file uses sorted
groups of four. The recursive proofs use a buffer potential for batching.
The skeleton argument below gives another way to see the batch count.
The compiler can find a different tree from either proof.

The packet method also works for the dual by complementing and reversing
the order. We make no priority claim.
Compare the [earlier expected bound](UPPER.md) and
[Matthias's 2025 question](https://matroidunion.org/?page_id=2435).
A single sequence of parentheses describes the chain case. The tree
here may branch without restriction.

## Problem and representation

Select a team under nested quotas, for example on individual labs,
departments, schools and the whole university. Each item has a unique
strict key after breaking ties. Each node bounds how many leaves of
its subtree may be selected. Maximise weight among teams of maximum
cardinality. Disjoint subtrees have independent constraints.
See [Fife and Oxley](https://www.math.lsu.edu/~oxley/LaminarMatroids_revised.pdf)
for the matroid class.

Meld the child outputs and pop minima until within capacity. At each
threshold the number strictly above it is the sum of the child counts
capped by the quota. This is exactly the rank of the heavy subset since
independent sets can be trimmed. Hence the root gives greedy's basis.
Node sizes and numbers of pops are weight independent. Conversely a tree
merging disjoint children, inserting fresh items and then doing a fixed
number of pops at each node has this form. Use the actual outgoing
sizes as quotas, ignoring empty pops. A forest gets a free root meld.
Thus the recursive solves below are again laminar. No persistent copies
of heaps or observations of intermediate answers are allowed.

## The algorithm

First reduce to a tree of h ≤ n/2048 batches by the lemma below.
Each batch melds the child outputs, adds a disjoint set of arrivals,
then pops k minima. Across the tree there are n arrivals and d=n−r
successful pops. Within each batch take arbitrary full packets of 16,
leaving fewer than 16 unpacketised. Let m be the total packet count.

At high rank (2d ≤ n), sample rank 12 of each packet. In the sample tree
request ceil(k/12) pops per batch. A surviving representative certifies
the five largest elements of its packet. Contract all these winners.

At low rank (2d > n), sample rank 5 of each packet. Pool the four
smaller members from each packet with all unpacketised arrivals in the
same batch. Split this pool into groups of twelve, last possibly smaller.
Also sample the minimum of each group as an auxiliary representative.
Request floor(k/12) pops per batch. A missing rank-5 representative
certifies the five smallest elements of its packet as losers. Delete
those losers. A missing auxiliary gives no certificate of its own.

In both cases solve the sample tree recursively to determine final
membership. Then recurse on the residual minor of the **original**
instance. Restore any contracted winners. Contract by subtracting the
number of fixed winners in each subtree from its quota and removing
their leaves. Delete by simply removing the excluded leaves. Both
operations preserve the desired optimum since it is still feasible
after reinserting the certified items. There is no need for the
weight-dependent batched tree to preserve all feasible sets.

## Why the certificates are sound

Fix t. Call an item cheap if its key is at most t. Write q,p for
the full and sampled cheap counts at corresponding boundaries. Meld
adds child counts, preserving either direction of a scaled inequality.

**High rank.** Maintain q ≥ 12p. Each cheap representative has twelve
cheap witnesses in its disjoint packet. Pops preserve the inequality
since (q−k)₊ ≥ 12(p−ceil(k/12))₊. For a surviving representative take
t equal to its key. Along its path to the root p remains positive.
Popping it or any heavier member of its packet would leave q zero
at the end of that batch. All arrivals precede the pops. Contradiction.

**Low rank.** Maintain q ≤ 12p. Think of the *top twelve* of each
packet as a group represented by its minimum, the fifth-smallest key.
The auxiliary groups cover the rest. Every cheap item belongs to one
group of size at most twelve with a cheap minimum. Pops preserve the
bound since (q−k)₊ ≤ 12(p−floor(k/12))₊. At the top threshold this
also proves no sampled underflow, since q ≥ k before full pops.
If a main representative is popped, set t to its key. At the end
of that batch p=0, hence q=0. All five members at most t from the
packet have already entered and lie below that node, so all are lost.
We need only final absence, as every absent sample was popped somewhere.

## Progress

If z main representatives give certificates the residual has n−5z
items. We need to pay for the sample and still gain a constant fraction.

* High rank. The sample has m items, 16m ≥ n−15h. At most d/12+h
  pops succeed. Thus 5z−m ≥ 4m−5d/12−5h ≥ n/24−9h.
* Low rank. A batch with x=16j+l arrivals contributes ceil((4j+l)/12)
  auxiliaries, at most x/48+2 since l<16. Thus their total u ≤ n/48+2h.
  At least d/12−h pops succeed, of which at most u hit auxiliaries.
  Hence 5z−(m+u) ≥ 5d/12−5h−m−6u ≥ n/48−17h.

Both gains exceed n/96 for h ≤ n/2048. The two child lengths together
are at most 95n/96. The uncompressed limiting calculation at half rank
is instructive. Per 48 arrivals, the low-rank sample spends three main
representatives and one auxiliary. Two pops on average force at least
one main loss on average. Five deletions pay for four samples.

## Batching lemma for arbitrary trees

Here are details to avoid assuming a bounded height or large leaf bins.
Set B=32768 and solve n ≤ B directly. Remove redundant unary nodes
and binarise branching with unconstrained melds. Quotas on singletons
are allowed. Mark nodes with more than B leaves. These form a rooted
skeleton. Call its leaves terminals. Their disjoint subtrees give
t ≤ n/B terminals, each with at most 2B leaves. There are t−1 binary
branch nodes. Keep each such node as one batch with no fresh arrivals.

A terminal subtree can be simulated exactly. Emit a batch inserting
its rejected items and popping them all, then a batch inserting its
survivors. This retains every label in the accounting.

Each unary skeleton node melds one small side subtree and pops a known
number. Cut maximal unary runs bottom up into chunks, closing a chunk
as soon as its side subtrees total at least B leaves. Each has at most
2B side leaves. There are at most n/B full chunks and at most 2t−1
short tails (one per skeleton edge after suppressing unary nodes, plus
the run above the top branch or terminal).

**Summarising a chunk with unknown input.** The incoming collection Q
has known size s. Simulate the side subtrees exactly. Run the path with
empty input, using the same scheduled pops as the full path, ignoring
underflow. Let F be the resulting set. Let D be all side leaves outside
F, including internal side rejections. If the known full output size
is w, the full answer consists of F and the largest w−|F| items of
Q union the path's local pops. Internal side rejections must be kept
out of this competition.

To see this, maintain the empty-start heap and a second heap initially
Q. Whenever the first pops an item, pass it to the second and pop its
minimum, preserving its size. Whenever the first underflows, pop from
the second alone, reducing its size. The union evolves exactly as the
full execution. The second heap retains the largest items seen at its
nonincreasing capacity, including when capacity reaches zero.

Emit one batch inserting the path's local pops and popping enough to
leave w−|F| items, then one batch inserting F. Account for the internal
side rejections by a separate child batch that inserts and deletes them
all from empty, melding its empty output at the first batch. This costs
at most three batches per chunk. In particular it never lets a heavy
but internally rejected item displace an incoming survivor.

Thus h ≤ 2t+(t−1)+3(n/B+2t) ≤ 12n/B ≤ n/2048. All local simulations
use O(B) labels apiece, never inspecting Q. Every side leaf occurs once.
Total comparisons are O(n) for fixed B. The constants accommodate a
simple proof and are not intended for implementation tuning.

## Evidence and limits

The [full comparison proof](../../FORMAL.md) covers the rank-12 and rank-5
construction, tree batching, both recursive calls and optimality under
the original quotas. It also establishes a smaller constant using sorted
groups of four. Lean uses a buffer potential for the batching lemma and
allows unsuccessful pops. [Skeleton.large](../../LinearMatroid/Skeleton.lean)
also checks the explicit skeleton accounting above.

The [checker](../../scripts/check_laminar.py) uses exact sample solves. Its assertions
are proved for arbitrary sizes in [PathCheck](../../LinearMatroid/PathCheck.lean)
and [PassCheck](../../LinearMatroid/PassCheck.lean). The [proof guide](../../FORMAL.md#what-the-laminar-checker-tests)
maps each assertion to its theorem and documents the hypotheses.
[QuotaMinor](../../LinearMatroid/QuotaMinor.lean) verifies the residual quotas,
[MeldQuota](../../LinearMatroid/MeldQuota.lean) the converse compilation, and
[DualQuota](../../LinearMatroid/DualQuota.lean) the dual comparison bound.
The [metered direct solver](RAM.md) separately bounds RAM charges.
The Python implementation is checked against examples.

The more general question is which other minor-closed families admit
a tree of disjoint merges and local operations preserving both scaled
threshold inequalities, with a way to batch small operations. Sharing
an input between two branches would invalidate the disjoint counting
argument. The [two-sided extension](TWO_SIDED.md) handles trees with both upper and lower quotas.
