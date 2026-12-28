# Even approximate tree layouts can cost as much as sorting

The [one-bit tree solver](PORT_CLOSURE.md) takes linear comparisons on
a supplied subcubic leaf layout. Could we always spend linear comparisons
choosing a layout that gets close enough for [one repair](../general/KEY_SEAL.md)?

**No.** On a family of binary matroids with n = 4m labels, write u for
the number of preliminary deletions and contractions, and d for the number
of missed winners of the resulting minor when solved by its one-bit tree
relaxation. Any method choosing those operations and a subcubic leaf layout
with u + d ≤ D with probability at least 1/2 on every order requires

    Ω(n log₂(n/(D+1))) expected comparisons on some order, for D = o(n).

The same asymptotic conclusion holds for E[u + d] ≤ D by Markov.
In particular even the target D = n/P with P tending to infinity costs
superlinear comparisons. The lower bound applies to **actual membership
error**, which may be much smaller than the reachable inversion matching.
It also applies when the goal is only a small maximum rank excess over
the true prefixes. Only the cost of choosing the layout is charged.

On this distribution **the optimum is public and constant**. Thus this
is a limitation of a preparation technique. It gives no lower bound for
general optimisation. It also leaves open a fresh constant-error prediction
on each recursive call. The [earlier graphic example](../ideals/HIDDEN_LAYOUT.md)
required linear information for low width. Here the obstruction grows
to sorting cost for a different goal.

[A shifted layout](PORT_SHIFT.md) matches the membership bound on
this input family and characterises all one-bit path relaxations by
two-sided quotas.

## Two sets of anchors

Use an invertible binary m by m matrix A such that every submatrix with at least
m/2 rows and k ≥ 16 columns has rank at least k/8. To see existence,
take independent fair entries. For fixed h rows and k columns, at most
2^((h+k) floor(k/8)) submatrices have rank at most floor(k/8), by
factoring them through that dimension. The failure probability is at
most 2^(−hk+(h+k)k/8) ≤ 2^(−mk/4), since h ≥ m/2 and h+k ≤ 2m.
There are at most 4^m choices. The probability of invertibility is
the product of 1−2^(−i) for i from 1 through m by exposing columns.
It is at least 1/4 by taking out the first factor and subtracting the
sum of the remaining failure probabilities from one. Thus for large
m we can fix a successful invertible matrix by free search.

Take four groups S,B,Y,T of m columns each, represented over GF(2) by

          S   B   Y   T
         [I   0   A   0 ]
         [0   I   I   Aᵀ].

Read all S first in public order. Then read the m pairs (b_i,y_i) in a
uniformly random permutation π of indices, with b_i first within each
pair. Finish with T in public order. Greedy takes S and B. After S
is contracted, y_i is a copy of b_i.

## What a good layout tells us at a cut

First take u = 0. For any price prefix X and layout edge with shores
L,R, put

    a = r(X ∩ L) + r(X ∩ R) − r(X),
    b = r(X ∪ L) + r(X ∪ R) − r(E) − r(X).

These are the connectivities in the restriction to X and after
contracting X respectively. Splitting just this edge raises rank on
X by min(a,b), by the two choices of its bit. Every further split
adds a nonnegative amount for every setting, by submodularity as in
[split width](SPLIT_WIDTH.md#many-edges-using-the-original-rank-everywhere).
The final rank excess is the excess number of greedy winners in X,
at most d. Hence min(a,b) ≤ d simultaneously at every edge and prefix.

With u preliminary operations, place the removed labels anywhere on
existing leaves for bookkeeping. At each edge, on each original prefix,

    min(a,b) ≤ d + u ≤ D.                                      (1)

Indeed apply the previous argument to the surviving prefix. Each
operation reduces either connectivity by at most one. For restriction
connectivity, deleting a prefix member drops at most one side rank by
one. Contracting a prefix member is an ordinary contraction in the
restriction, handled by duality. Deleting an exterior member has no
effect. Contracting an exterior member drops each side rank by at most
one and if either drops the total drops too. The contraction connectivity
case follows by duality on the complementary prefix. These comparisons
use the inherited shores throughout. They require no correctness of
the preliminary choices.

Take X to include S and the first j complete pairs. Call those j indices
early and the remainder late. Here are the two useful implications,
where K = 9D+15.

* If at least half of S is on the left and a ≤ D, at most K early
  b's are on the right. Indeed each side's contribution to a is its
  rank beyond its own S and early B columns. For early b's on the
  right with y on the left, the latter contribute independent missing
  B coordinates on the left. There are at most D of these. For the
  remaining early b's on the right, their y's on the right project
  to the missing S rows on the left. The rectangle property bounds
  this second count by 8D+15.
* If at least half of T is on the right and b ≤ D, at most K late
  b's are on the left. After contracting X, we have just the late B
  coordinates, their copies and T projected to these rows. Relative
  to the basis of late b's, the right side's excess rank is at least
  the rank of T on the right projected onto late b's on the left.
  Transpose and apply the same rectangle property.

## Reading an approximate permutation

Choose a centroid s for the mass S and a centroid t for T. Each branch
away from its centroid has at most half the corresponding mass. Existence
follows by walking towards a branch of more than half the mass until
none remains. For D = o(m) and sufficiently large m, neither centroid
is a leaf, even with all removed labels placed on the same leaf.

Project each b onto the path from s to t at its closest vertex. Read
them in that path order, breaking ties by public ID. This permutation
σ depends only on the output of the preparation.

At every path edge the s side contains at least half of S and the t side
at least half of T. Thus by (1), for **every** j, either at most K early
b's lie on the right or at most K late b's on the left.

For a branch off this path, both anchor majorities are outside. Apply
the first implication with the branch on the right and the second
with the branch on the left. As the penalties are symmetric in the
shores, either at most K early b's or at most K late b's lie inside.
Choose j splitting its b's as evenly as possible. A branch therefore
contains at most 2K+1 of them. This works also when s = t. At most
three branches attach at any vertex, so a tie has size at most 6K+3.

Consider the first j positions of σ. Just before its last group of
ties, the number of late indices already included is at most the
number of early indices still outside, because the prefix length is
at most j. Hence at most K are late, using the path edge test or
the empty prefix. Including the last group raises this to at most
7K+3. The two j-prefixes thus differ in at most 14K+6 labels.
Summing over j gives

    Σ_i |pos_π(i) − pos_σ(i)| ≤ m(14K+6).                     (2)

Each label contributes once per separating prefix. The same proof
allows any degree Δ with 3 replaced by Δ in the tie calculation.

## Counting leaves

For fixed σ, encode the displacement of every index by a sign and a
nonnegative magnitude. By (2) at most

    2^m binom(m(14K+7),m) ≤ (2e(14K+7))^m

permutations can succeed. Divide by m! ≥ (m/e)^m. With fixed coins
and q binary comparisons, the probability of any successful stop by
depth q is at most

    2^q (C(D+1)/m)^m

for an absolute constant C. This bound also holds after averaging
the coins. Taking q half of m log₂(m/(C(D+1))) proves the claim
by the tail bound on expected cost. For expected error D use the
success event with budget 2D. For D = 0 it holds almost surely.

## A matching upper bound for maximum prefix error

For **every matroid**, finding a subcubic leaf layout whose one-bit
relaxation has rank excess at most D on every true prefix takes

    O(n(1 + log₂(n/(D+1)))) comparisons,    0 ≤ D < n.

Thus the lower bound for this weaker target is tight for D = o(n).
No preliminary fixings are needed. Divide the strict order into
consecutive buckets of size D+1, allowing a shorter last bucket.
Balanced multiselection costs the displayed bound by linear selection
at the middle bucket boundary and recursion on both sides. Keep any
order inside each bucket.

Take a path of n vertices, attaching the labels in this layout order,
one per vertex. Move each label onto its own pendant leaf. For the
prefix X of the first k layout labels select each pendant bit exactly
when its label belongs to X. The leaf costs then cancel their edge
deductions. Select the first k−1 path edges for k ≥ 1. The first k−1
path vertices evaluate the full rank, the kth evaluates r(X), and
all later vertices evaluate zero. After edge deductions we have exactly
r(X). For k = 0 use no bits. Dominance of the relaxation gives equality
at every layout prefix, in particular at every bucket boundary.

A true prefix adds at most D labels beyond a completed bucket boundary,
unless it is itself a boundary. Each added label increases the excess
by at most one. This establishes the claim. Errors at different buckets
can accumulate in membership, so this proof supplies no corresponding
upper bound on d.

## Consequence for the research programme

A thin common interface may force the algorithm to resolve an
interleaving that the original problem ignores. Even if we hand
the algorithm the true basis, the layout can require sorting.
A way around this example is to settle **whole groups** of anchors
before building any layout. Here a linear number of comparisons
against the extreme anchors can check the two outside groups, then
contract S and delete T on this law. More generally, to justify these
fixings, check S is independent and its maximum precedes the minimum
of the rest, and that the complement of T spans and precedes T.
The residual parallel pairs are immediate. This uses linearly many
fixings, outside the lower bound's small-u regime.

[Lean](../../LinearMatroid/PortSorting.lean) checks the cut and branch
arithmetic, tie allowance and the conversion from prefix disagreements
to total displacement. Matrix existence, rank estimates, tree geometry
and counting are written proofs.
