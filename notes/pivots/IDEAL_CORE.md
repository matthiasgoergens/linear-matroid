# A majority of winners from another matroid

[Noisy majorities](../sampling/NOISY_CORE.md) allow mistakes in a recursive
auxiliary problem. For restrictions the best expected score is
a distance to a transformed basis polytope at balanced rank.

[Balanced uncertainty](../cuts/PAIR_OVERLAP.md) separates the two parameters
on general transcripts. Any two answers share at least n/12 labels,
yet four possible answers give every label a win exactly twice.

A comparison transcript can support a useful recursive call even
when **no contraction** achieves a positive [majority](../certificates/MAJORITY_CORE.md).
The call may solve a different matroid on some labels. We can test
it using only the ranks on possible prefixes. Ordered buckets have an
exact formula for how much this buys.

Minimise in a strict order extending the transitive transcript P.
Let G(π) denote the minimum basis on order π. Choose any subset U
and matroid N on U. Require that for **every** compatible order π,

    greedy(N, π restricted to U) ⊆ G(π).

Call the score 2w − |U| where w is the rank of N. Empty U scores
zero. Let A be the maximum score. Let C be the maximum score using
the [contraction construction](../certificates/MAJORITY_CORE.md), and let I be the
minimum of |G(π) ∩ G(σ)| over two compatible orders. Then

    C ≤ A ≤ I.

The first inequality follows by taking the restriction of a contraction
to its possible winners. For the second, both orders have at least w
winners in U, hence at least 2w − |U| common winners there.

**Algorithmic consequence.** The sufficient condition in MAJORITY_CORE
holds with A in place of C. Orient to the smaller rank r. For some
fixed integer d ≥ 1 it suffices to learn P in expected linear comparisons
with E A ≥ r/d when n < 4(2d+2)r. Find a maximiser by unweighted search.
Solve N and contract its winners in the original problem. Potential
n + 2d min(rank,corank) pays for N by its corank |U|−w and for the
second child by its rank r−w, exactly as in the previous proof.
This uses the arbitrary-matroid goal. For a restricted class one must
check that the chosen auxiliary problems also have solvers.

## A test on ideals

For an ideal J of P restricted to U, put

    L(J) = {z : every weak P-predecessor of z in U lies in J}.

Here weak includes z itself. This is the largest global ideal with
trace J. It is downward closed by transitivity, it has exactly that
trace by the ideal condition, and every ideal with that trace is
contained in it. Every x available immediately after J in U is
available immediately after L(J) globally. Indeed each strict
predecessor of x has all its weak U-predecessors in J.

For each such J,x impose

    f(J+x) − f(J) ≤ r_M(L(J)+x) − r_M(L(J)).                 (1)

For a proposed N take f to be its rank on ideals. Necessity follows
by putting L(J) first, then x. Sufficiency is diminishing returns,
since every actual prefix before x with that trace lies in L(J).
In particular one tests just one exterior completion per visible
prefix, even though the order can interleave U and its complement.

To find the best N on U, maximise f(U) over nonnegative integer
functions on these ideals satisfying (1), f(∅)=0, monotonicity and
submodularity. This is exact. The increments are at most one, so
f(J) ≤ f(K)+|J−K| by adding J−K to K in topological order.
The [ideal extension lemma](../exchanges/SWAP_COMPONENTS.md#turning-a-component-into-a-matroid) gives
a matroid on U with ranks

    r_N(X) = min_J (f(J) + |X−J|).

This formulation also shows that A depends only on the possible
prefix ranks of M. There is no running time claim for this search.

## Ordered splits and buckets

Whenever every label of one part is known cheaper than every label
of the next, **A adds exactly** across the ordered parts. Work on
the slices obtained by contracting all earlier parts and restricting
to the current one. Greedy agrees with the separate slice answers.
The direct sum of local auxiliary matroids is feasible globally.
Conversely slice any global auxiliary matroid in the same way on
the visible labels. Each slice is feasible since any internal order
extending its local comparisons extends to a full order of the parts.
Ranks and support sizes add. The same additivity holds for I by
choosing the two orders independently within each part.

Suppose now P consists of ordered buckets with no internal comparisons.
Write Bᵢ for bucket i and rᵢ for the rank function of its slice. Then

    C = A = I = Σᵢ [2rᵢ(Bᵢ) − |Bᵢ| + max_{X ⊆ Bᵢ} (|X| − 2rᵢ(X))].

Indeed within one bucket every basis is possible by putting it first.
The maximum union size of two bases is

    min_X (2rᵢ(X) + |Bᵢ−X|)

by the matroid union theorem, extending the two independent sets
to bases. Equivalently add a third uniform matroid for leftovers
and use the [partition criterion](FLAT_PREFIX.md#return-to-exactly-two-bases-without-upsetting-the-order).
Subtracting from twice the rank proves the formula for I.

Here is an explicit single contraction attaining it. Take a maximiser
Xᵢ in each bucket and a basis Tᵢ of Xᵢ in its slice. Contract the
union T of those bases provisionally. Its rank is at most Σᵢ rᵢ(Xᵢ).
Each x in Xᵢ is spanned by T together with its certified predecessors,
since these include the whole earlier prefix. Thus the contraction
margin is at least the displayed sum. The two inequalities at the
start give equality throughout.

There is a direct accounting check. For any seed T let S be the
members of the current bucket spanned by T and the earlier prefix F.
Write B for the prefix through this bucket. By submodularity on
T ∪ F ∪ S and B,

    r(T ∪ B) + r(F ∪ S) ≤ r(T ∪ F) + r(B).

So the slice rank of S costs at most the drop in residual rank of T
as we advance through the bucket. These drops telescope.

On rank-half inputs the score is zero precisely when every slice
can be partitioned into two bases. Even a single imbalanced slice
prevents zero. This gives a way to quantify the exact obstruction
left by quantile selection, including density defects inside buckets
whose ranks are perfectly balanced.

## Eight labels separate the constructions

In U(4,8) use the two groups {a,b,c,d,e} and {x,y,z}. The transcript
consists of just

    a,b < x       b,c < y       d,e < z.

All three labels on the right can individually occur among the
first four, and all five on the left can individually be excluded.
Indeed every label has at most two predecessors and two successors.

Take U = {a,b,c,d,e} and N uniform of rank three. Before the third
member of U we can have seen at most one of x,y,z, since any two
require at least three distinct predecessors. Thus the first three
of U always win. The score is one. The two possible initial sets
{a,b,c,x} and {c,d,e,z} meet only at c, so A = I = 1.

Yet C = 0 in **both** orientations. For a seed of size j < 4 every
extra skipped label must have at least 4−j predecessors outside the
seed. At j ≤ 1 this is impossible. At j = 2 in the forward case,
skipping all three would require a seed avoiding all five predecessors
and all three heads, impossible. In reverse only b has two predecessors.
At j = 3 there are at most three extra labels forward. In reverse,
if the seed misses at least two of x,y,z, there are at most three
unseeded labels on the left. Otherwise at most one of x,y,z remains
to act as predecessor, giving at most two extra skips. For j ≥ 4
the rank is four and there are only eight labels. This proves that
no seed skips more than twice its rank. Direct sums amplify the gap
linearly because contractions and these predecessor tests separate
over summands. This exhibits a limitation for a fixed transcript,
not a lower bound for solving uniform matroids.

## Checks

[Lean](../../LinearMatroid/IdealCore.lean) checks the largest-prefix argument,
the equivalence of the two rank tests, the bucket inequality and
both finite claims on the eight labels by kernel reduction over the
256 masks. The extension theorem is in
[IdealExtension.lean](../../LinearMatroid/IdealExtension.lean). The optimal
score formula, partition argument and algorithmic composition above
are written proofs. Producing linear expected A on all required
instances in linear comparisons remains open.
