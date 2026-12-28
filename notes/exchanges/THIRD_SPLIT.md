# Matching with two copies of the precedence constraints

[A mandatory six-cycle](THIRD_CYCLE.md) can survive every cheap rank
split, even when the original graph has a perfect matching. The
induced graph on the Hall rectangle gives a separate rank test.

The [third-mode argument](THIRD_MODE.md) works with unequal local
ranks. Applying it in both directions improves the interval bound
to **at most floor(9k/2) lost pairs** after k exceptions. We can
also drop the given positions on a common line, replacing them by
an acyclicity test on only the comparisons needed in the proof.

## Setup and theorem

Use the [rank split](RANK_SPLIT.md) setup. Contract common winners
and delete common losers from two greedy optima G,H under orders P,Q
on the same matroid. They now partition the ground into two bases
of size d. Remove k labels and partition survivors into rows and
columns. For example use the surviving reversed exchange components
at G and H. We want disjoint pairs x from G and y from H in the
same row and column with x before y in P and y before x in Q.
The proof also works with any specified graph of acceptable pairs.

Take any rank split tree of price c, allowing a single leaf of price
zero. At a leaf write X,Y for the surviving G,H labels there. Let A
and B fix everything outside the leaf according to G and H respectively,
contracting winners and deleting losers. X is a basis of A and Y of B.
Write x,y for their sizes. The two local fundamental graphs are induced.

**Test.** For each D ⊆ X and S ⊆ Y with no acceptable pair between
them, make two copies p(v), q(v) of each leaf label. Add these arcs.

1. For an A exchange i → j at X put p(i) before p(j). Across
   different rows put both copies of i before both copies of j.
2. For a B exchange j → i at Y put q(j) before q(i). Across
   different columns put both copies of j before both copies of i.
3. For every i in D and j in S in the same row and column, impose
   at least one of p(j) before p(i) or q(i) before q(j).

Require some choice in step 3 giving an acyclic graph. One can
check only a maximum-deficiency rectangle per leaf. There is no
need to satisfy all rectangles simultaneously. For true inversions
one can try the directions supplied by the orders that forbid
the pair. Any successful choice works since we are only bounding
the size of this particular rectangle.

**Theorem.** If the test succeeds in every leaf, there are at least

    d − floor(9k/2) − 8c

disjoint acceptable pairs. In particular the common-line hypothesis
of the interval theorem gives all the arcs in a single leaf with
the original positions and c = 0.

## Why the local inequality survives

Topologically sort the copies. These positions are private to the
proof. They give X in A on p, Y in B on q and the required separation
for arbitrary mixtures. Step 3 is exactly the condition for building
the third positions on D and S. The proof never uses a comparison
with an outside label after fixing the leaf.

Let a and b bound the numbers of A-only and B-only winners on a
common order. Take their exact maxima. Since the difference of the
counts is always x−y, their sum is the maximum common-order Hamming
distance Δ in the leaf.

Use the three random row modes and score winners of B. There is
one change to the [ticket count](THIRD_MODE.md#count-winners-three-ways).
Some Y labels may lose in A under pure q. Omit these at most b
labels from the score, keeping them in all greedy scans and in
the third-position construction. All remaining labels in native
mode win in A by row decomposition, so the score is at most y+2a.
Each omitted label costs at most two tickets. For T = |D|+|S|,

    x+y+T ≤ 3y + 6a + 2b.

Now switch the roles of A and B, p and q, rows and columns, and
D and S. The same placement still qualifies, giving

    x+y+T ≤ 3x + 6b + 2a.

Adding gives 2T ≤ x+y+8Δ. A maximum independent set in the
bipartite acceptable graph is exactly a largest such rectangle
by total size. By bipartite matching duality its size is the leaf
size minus the maximum matching size. Hence at most 8Δ labels
remain unmatched in that leaf.

The [rank budget](RANK_SPLIT.md#concatenating-two-witness-orders)
gives ΣΔ ≤ k+2c. Thus across the original 2d labels at most
k+8(k+2c) are unmatched. Divide by two and round down.

## The test can forget whole parts of the orders

Take two disjoint copies of the rank-two vector matroid

    x₁ = (1,0), x₂ = (0,1), y₁ = (1,0), y₂ = (1,1).

Within each copy take P = x₁ y₁ x₂ y₂ and Q = y₁ x₁ y₂ x₂.
The first order takes the x labels and the second takes the y
labels. Both partitions use private pairs {xᵢ,yᵢ}. Cross-pair
exchanges are x₁ → y₂ at the first basis and y₁ → x₂ at the second.

Concatenate the copies in opposite block orders in P and Q. No
common line preserving the full orders separates the cross-pair
exchanges. Indeed in copies L,R listed L first by P and R first
by Q it would require

    p(y₂ᴸ) < p(x₁ᴿ) < q(y₂ᴿ) < q(x₁ᴸ) < p(y₂ᴸ).

The two-copy test simply places both versions of L before both
versions of R, using level 1 before level 2 inside each. It
preserves every required comparison. This example illustrates
the distinction even at price zero. The general test can still
fail when required arcs form cycles.

## Consequence for private partitions

In the [posterior bound](THIRD_MODE.md#a-posterior-test-that-permits-large-groups)
one can replace 14e by 9e. More generally, for any two posterior
draws one can choose the split tree after seeing both. Use acceptable
pairs that reverse and share both groups. Add 8 times the expected
split price when the tests hold. This permits comparisons unrelated
to the two local exchange graphs to interleave arbitrarily.

[Lean](../../LinearMatroid/ThirdMode.lean) checks the inequalities
for omitted labels, the two orientations and the tree budget, in
addition to the order construction and counting lemmas. The graph
test and its application to the minors are written arguments.
