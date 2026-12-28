# Pay for winners across a cut

[Independent references](FLEXIBLE_BLOCK.md) allow a different basis
at every block and in each polarity, even on overlapping schedules.

[Colour pooling](COLOUR_POOL.md) bounds the distinct external winners
for q consecutive blocks by O(√(qD)) and constructs reusable local
shortlists with a logarithmic number of fixed release requests.

[Local core accounting](../batches/LOCAL_CORE_BILL.md) reduces the cubed double
logarithm in the uneven bound to b(x) L(x), where b is the double
logarithm and L is the general optimisation rate at size x.

[Release ranges](../layouts/RELEASE_RANGE.md) identify the load with the
range of winner counts over all releases and give a bound using
only the distribution of loads along a single layout.

[Load variation](LOAD_VARIATION.md) identifies the exact connectivity
path measured by this statistic. [The pivot obstruction](../structure/PIVOT_LOAD.md)
survives even polynomially many global quantile cuts.

Fix a matroid, a reference basis B, a binary hierarchy with the n
labels as singleton leaves, and a strict cheap-first order. Let X
be the outsiders. At each subtree U ask two questions.

* Contract B outside U. Run greedy on the rows in U against **only
  external outsiders**. Keep the list of winning external outsiders.
* In the reversed dual repeat with reference X. Keep the list of
  winning external rows.

Write s(U) for the sum of the two list lengths. Call this the load.
It need not be known in advance. The lists are cheap to calculate
**together**, even though writing them or describing their problems
may entail a lot of uncharged structural work.

**Theorem (written proof).** With b(t) = 1 + log₂ log₂(2+t), the
minimum basis takes expected

    O(n + Σ_U s(U) b(s(U))³)

comparisons. A simpler version takes O(n + Σ_U s(U)²) in expectation.
Both recover every intermediate optimum on U with the outside fixed
to B. The estimates use just the original order. Charge separately
for choosing the basis and tree, then take expectations if random.

In particular on a balanced hierarchy s(U) = O(|U|^α) for any fixed
0 ≤ α < 1 suffices for linear comparisons. At dyadic size 2^j there
are O(n/2^j) nodes for a tree splitting by halves. The remaining
series is bounded by a geometric decay times a polynomial in j.

## Algorithm

Make one [batch correction](../batches/BATCH_CORRECTION.md) call per polarity
for the whole tree. The reference in each problem consists of all
internal labels of that polarity's basis. Its number of errors is
exactly the corresponding list length. Thus the two calls fit either
budget, using log₂(2+x) = O(1+x) for the simpler version.

Now compute the [two endpoints](../exchanges/EXCHANGE_BOUNDARY.md) bottom up.
In the lower solve admit all internal labels and the first list,
keeping outside rows contracted. Every omitted external outsider
lost in the cross-only solve, so it still loses after adding internal
outsiders. This gives precisely the internal winners L with all
external outsiders present. The complementary dual construction
gives the internal upper set D. In any larger release of labels with
the rest fixed to B, every member of L still wins since its greedy
predecessors only shrink. By duality every label outside D in U
still loses. Moreover

    |D − L| = |D| − |L| ≤ s(U).

Indeed each external winner takes one internal slot in its polarity.
The first list bounds |B ∩ U| − |L|, the second |D| − |B ∩ U|.

In both endpoint solves and the optional solve with the outside
fixed, first contract all certified child winners and delete all
certified child losers in primal coordinates. This is safe since
each target is a larger release, also when some external labels
have been omitted. Lift the answer by restoring the contracted
winners. At the root the endpoints agree.

Each solve has at most s(U) plus the two child loads in free labels,
with a single local label instead of children at a leaf. Comparing
every pair gives the squared bound, since each load occurs at most
twice in these sums. For the first bound use the [general solver](../general/CHANNEL_RAMPS.md)
on m free labels in expected O(m b(m)) comparisons with fresh coins.
Charge to the largest of at most three summands, using b(3t) = O(b(t)).
The extra two powers of b occur only in preprocessing.

## How different can load be from graph size or connectivity?

The two cross-only solves use disjoint types of endpoints. Matching
their outsiders to displaced rows by [improving exchanges](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
bounds s by the crossing matching number. Also s ≤ λ(U) since the
first list has size at most r(E − U) − |B − U|, and the second at
most r(U) − |B ∩ U| by reversing the roles of U and its complement
in the primal. For this last identity the dual cross problem on
X inside and B outside is dual to the primal one with those same
free labels. These inequalities can both be very loose.

Take a binary representation [I | A] with q rows. Order the labels

    x₁, b₁, x₂, b₂, …, x_q, b_q.

Set A[j,i] = 1 for j > i, zero on the diagonal, and leave the
strict upper triangle arbitrary. Group each pair as siblings and
use intervals of pairs above them. Across any such cut the specified
entries in either crossing submatrix (x cheaper than b) are all
ones. By [ordered matrix completion](../layouts/ORDERED_MATRIX.md) each list
has size at most one. Singletons also have load at most one.

Yet the first half of the columns and last half of the rows form
a complete improving bipartite graph for even q. Make the upper
right half-size square an identity matrix and the middle cut has
connectivity at least q/2 by the rank formula in basis coordinates.
Even the original reference misses at least q−1 winners. In any
completion, differences of consecutive columns i and i+1 have
last nonzero entry at row i+1, so these q−1 vectors are independent.
This separates the parameters for the given reference and tree.
It makes no hardness claim about finding a better reference.

## Remaining obstacle

A good tree can depend on the order, and the batch only evaluates
the supplied cuts. We do not know how to choose a reference and
hierarchy with linear expected total charge for every input.
[Lean](../../LinearMatroid/BatchCorrection.lean) checks external winner
persistence and the squared tree bill. The [tests](../../scripts/check_batch_correction.py)
check both pruned endpoints for every cut of each small instance.

## Even the best tree can be expensive

For a uniform matroid let k = |G − B|. **Every binary hierarchy has
total load Ω(k log k)** for large k, even if chosen with full knowledge
of the order. This lower bound concerns the sufficient condition,
not the comparisons performed. Selection itself takes linear time.

Mark the k expensive rows in B − G and the k cheap outsiders in G − B.
If U contains a and b marks of these respective types, its first list
has length at least min(a,k−b). Indeed after contracting external rows
the free matroid is uniform. Either every marked internal row loses,
or every marked external outsider wins because it is cheaper than
a winning row. The dual gives min(b,k−a) in the other direction.
Writing m = a+b gives

    s(U) ≥ min(m, 2k−m).

Descend from the root while there are more than k marks, always
choosing the child with more marks (break ties arbitrarily).
For k ≥ 1 this stops with k/2 ≤ m ≤ k. Throughout this subtree
each node pays at least its number of marks. For any integer d ≥ 0
the total charge c in a subtree with m ≤ k marks satisfies

    c + 2^d ≥ d m + 1.

At a leaf use d+1 ≤ 2^d. For d positive at a branch apply the
inequality at d−1 to both children and add the root's m.
The case d = 0 is immediate. Taking d = floor(log₂ k) proves
the claim. [Lean](../../LinearMatroid/CutObstruction.lean) checks the
counting implications and tree bound, assuming the uniform
no-inversion implication in each polarity.

In particular no distribution over bases and trees chosen without
comparisons can ensure linear expected total load on every order.
For rank n/2 and a uniform random order, each fixed basis misses
n/4 winners on average. Since k ≤ n/2, at least a constant probability
mass has k ≥ n/8. Average over the preparation coins and fix a hard
order. Even allowing a free choice of tree afterwards cannot help.
This motivates switching methods locally or first moving the basis
towards a weight threshold.
