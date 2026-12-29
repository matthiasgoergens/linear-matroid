# Pay the log-log factor only on matched pairs

[Paths with a shared middle](../batches/TRIPLE_SAMPLE.md) extend the private fallback construction to three roles using only the endpoint copies as matroid elements.

[Prescribed greedy matching](ORDERED_MATCHING.md) recovers disjoint
exchanges in any public priority order. Decreasing prices give a
factor-two approximation at every cardinality budget. The required
order can itself encode sorting.

In a known bipartite graph on n vertices keep the edges whose column
key is cheaper than their row key. Let k be the maximum matching size
of these active edges. We can return an actual maximal matching in

    O(n + k log₂(2 + log₂(2+k)))

expected comparisons, for every fixed weight order and without knowing
k. This improves the [greedy pilot](MATCHING_PILOT.md) by replacing its
last step. It uses the [general comparison bound](../general/CHANNEL_RAMPS.md)
as a black box on **transversal matroids only**. Applied to improving
exchanges crossing an arbitrary partition it identifies at most 2k
exceptional labels, with the same [forced splitting guarantee](MATCHING_PILOT.md).
In particular k = O(n/log log n) now suffices for linear comparisons.

## What a leaf must do

Require a maximal matching whose **endpoint set** is stable under
removing any subset of the unmatched vertices. At a leaf use the
[private fallback construction](THRESHOLD_COVER.md) on all its rows.
Add one private item at the row key to each row. Real columns may
match their public neighbours and private items only their own row.
Find the cheapest transversal basis and assign it to the rows by
any feasible assignment, without further key comparisons.

Every assigned real column is cheaper than the row, else its unused
private item would improve the basis. An unmatched row uses its
private item, so no unmatched column can improve that item either.
The real edges therefore form a maximal matching.

For stability, lift every candidate matching on a subgraph to the
same ambient item set by paying a private item for **every** unmatched
row, including absent ones. The preference between two endpoint
sets is the lexicographic order of these lifted bases, preferring
inclusion at the cheapest difference. It is independent of the
subgraph since the omitted rows contribute common private items.
A feasible endpoint set determines its lifted basis uniquely and
vice versa. Deleting unused vertices removes alternatives but leaves
the best one feasible. The endpoints thus stay unchanged, even if
their assignment changes.

## Why recursive pilots remain stable

Preassign independent masks on all original vertices at every node
of a fixed depth recursion. View each leaf as operating on the
vertices in its path rectangle that have not yet been matched.
Process the leaves from left to right. This is the alternating
row and column recursion of [the pilot](MATCHING_PILOT.md) with
filters temporarily omitted. A sequence of stable matchers is
stable. Deleting vertices unused in the whole sequence preserves
the first output, so the same deletions occur at the second step,
and so on. The sequence is maximal because every edge has a leaf.

The pending filter merely skips vertices with no remaining active
edge in the second child's rectangle. Stability guarantees that
putting the filter back preserves matched endpoints. Thus the
first child is stable for each fixed tape independent of the
parent mask. If an absent row has a free neighbour after that
child, adding it must match it, by stability and maximality.
The same goes for columns. This proves the same 3-to-1 sampling
charge as before. The identities of the returned pairs need no
stability.

## Cost

For any nondecreasing leaf rate b(n) ≥ 1 with expected cost at
most s b(n) on s ≤ n vertices, take h = ceil(log₂ b(n)) rounds.
Each round splits both axes. As in the pilot the expected total
size satisfies S₀ = n and S_{j+1} ≤ S_j/2 + 9k. Therefore

    Σ_{j<h} S_j ≤ 2n + 18kh,
    b(n) S_h ≤ 2^h S_h ≤ n + 18k(2^h−1).

The total is O(n + k b(n)). Take b(n) a sufficiently large constant
times log₂(2+log₂(2+n)). For k below √n the second term is O(n),
and otherwise b(n) = O(b(k)). This is a written reduction and
inherits the proof status of the general comparison theorem.

## A direct linear case

If the allowed row sets of the columns are laminar, the leaf itself
takes deterministic linear comparisons. Include singleton row sets
for the private items. For each allowed set D give capacity |D| to
the items whose allowed sets are contained in D. Empty sets are
loops. These quotas are necessary for matching. For sufficiency
take any subfamily of selected items. Its maximal distinct allowed
sets are disjoint and their quotas bound the subfamily size by the
size of their union. Hall's condition follows. Use the
[laminar solver](../heaps/LAMINAR.md) once. Transposing the graph and reversing
priorities also works. More generally process a cover by such
subgraphs in any order, dropping matched vertices as above. Linear
total vertex incidence suffices, even if the edge count is quadratic.

[Lean](../../LinearMatroid/StableMatching.lean) checks stability of unique
optima, restriction and composition, the pending implication and
the geometric ledger. The transversal reduction and comparison
algorithm are written proofs. The [checker](../../scripts/check_stable_matching.py)
uses sorted keys and direct scans in place of the costed routines.
