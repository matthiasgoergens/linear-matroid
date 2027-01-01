# Skipping a chain of repeated nominations

[Random representatives](NOMINATION_DEPTH.md) save a logarithmic factor in the group charge for binary matroids with zero uncovered mass.

A [collision](COLLISION_WAVE.md) can travel through r rows even
when there is just one winner left to find. There is a shortcut
when starting from singleton rows. Use the [representative
algorithm](PREFIX_ROWS.md) and analyse its progress against
**any fractional grouping of the rows**. The algorithm sees none
of the groups.

A simple case gives the idea. Suppose a hidden partition has at
most k repeated positions among the singleton nominations **inside
each group**. The groups may be arbitrarily large. Suppose solving
the groups separately would miss e global winners. Then after
k+1 nomination rounds at most (k+1)e winners remain to find.
There is no hypothesis on how many rounds the separate merges take.
The factor k+1 is sharp for arbitrary choices of representatives.

## Algorithm

Fix a basis B of rank r in a matroid M. Minimise in strict order.
For S ⊆ B let F(S) be the greedy winners after contracting B − S,
excluding the contractions. All labels compete. As usual F is
monotone under inclusion and |F(S)| = |S|. Write G = F(B).

Start with D empty. Each row i outside D nominates the unique label

    xᵢ ∈ F(D+i) − F(D).

For each distinct nominee choose any one nominating row and add all
chosen rows to D simultaneously. Monotonicity and counting show
that F(D) grows by exactly the set of distinct nominees. This
is the shortcut. On the binary path in [collision propagation](COLLISION_WAVE.md#a-single-collision-can-travel-for-arbitrarily-long)
the first round leaves just one row and the second finishes.

At the basis (B − D) ∪ F(D), row i nominates the cheapest label
restoring full rank after i is removed. Indeed the old free winners
persist when i is released, so we can contract them and solve a
rank-one problem. Use [one batch of minima](RELEASE_OVERLAP.md#the-algorithm)
per round, in expected O(n) comparisons on n labels. Choosing
representatives by public IDs needs no comparisons. We may also
choose them adaptively, accounting separately for any extra tests.

## A bound using only the original input

Take any nonnegative weights w_P on row subsets P with

    Σ_{P containing i} w_P = 1     for every row i.

Define the original loads, uncovered mass and internal duplicates by

    a(x) = Σ_{P : x ∈ F(P)} w_P,
    e = Σ_{x ∈ G} (1−a(x))₊,
    k_P = |P| − |⋃_{i ∈ P} F({i})|.

Here u₊ = max(u,0). Total load is r, so e is also the total
excess over one. For a partition e counts missing winners exactly.
Let D_j be the rows added through j rounds and r_j = r − |D_j|.
Use empty rounds after finishing. For every t ≥ 1,

    r_t ≤ Σ_P w_P (k_P + 1 − t)₊ + Σ_{0 ≤ j < t} e_j,             (1)
    e_j = Σ_{x ∈ G − F(D_j)} (1−a(x))₊ ≤ e.

In particular the last sum is at most t e. One can use a different
fractional grouping for each t on the **same run**. The original
loads and nomination lists alone suffice for the bound with t e.

### Where the delays go

At the start of a round put D = D_j. Each group has p_P = |P − D|
rows left and a current answer

    A_P = F(P ∪ D) − F(D).

This has size p_P. Over the remaining winners the total current
load is Σ w_P p_P = r_j. Also each remaining winner keeps at least
its original load, by monotonicity. The current total excess above
one is therefore at most e_j.

Let v_P count distinct nominations inside P − D and let d_P
count the representatives chosen there. Always d_P ≤ v_P. For
each nominee x, all groups with a row nominating x include x
in A_P. Among them the groups containing x's chosen representative
have total weight one. The remaining weight is at most x's
current excess. Summing gives

    Σ_P w_P (v_P − d_P) ≤ e_j.                                  (2)

This accounts even for a whole group whose rows all lose their
chances to represent a nominee elsewhere. A group with no remaining
rows contributes zero.

After the first round p_P becomes k_P + (v_P − d_P). In each
later round it becomes at most

    (p_P − 1)₊ + (v_P − d_P),

since every nonempty group nominates at least one label. Iterate
using (x+y−1)₊ ≤ (x−1)₊ + y for y ≥ 0. Sum with weights w_P
and apply (2) to obtain (1). In particular the analysis needs
neither a clean partition of the residual matroid nor any bound
on the lengths of collision paths.

## Exact comparison bounds

For a single orientation take t rounds and contract F(D_t).
The remaining rank is r_t. With H = 1 + log* n and
L = ceil(H log₂(2H)), [low-rank repair](../repair/ROOT_REPAIR.md)
gives expected cost

    O(t n + r_t L log₂(2L))

for public representative choices. For fixed t, linear comparisons
follow whenever the right side of (1) is O(n/(L log₂(2L))).
This is a promise on the original order alone. With repeated keys
one round of nominations on r_j rows costs expected
O(m log₂(2+r_j/m)) on m keys by [batched jumps](../batches/SPAN_BATCH.md#a-tool-for-small-budgets),
using rank-one requests with internal ties resolved publicly.

For a second application run two copies, one on M and one on its
reversed dual, using arbitrary initial row bases. As in
[two-copy nomination](PREFIX_ROWS.md#algorithm), omit all settled
labels from the comparison pool but retain reference rows for
rank computations. Each queried minimum is a still-unreported
winner of its orientation, so omitting the other side's reports
is harmless. The two residual ranks sum to the comparison pool
size. Let b_t be the sum of the two bounds from (1), using t e
and minimising independently over the fractional groupings in
each orientation. The actual run needs none of this information.
For any T ≥ 1 the expected exact cost is at most

    O(n + Σ_{1 ≤ t < T} min(n,b_t) + min(n,b_T) L log₂(2L)).

Indeed stop at T, freeze both sets of correct decisions and finish
the remaining instance by the general solver. In particular with
fixed groupings and e = 0 on both sides, run to completion to get

    O(n + Σ_P w_P k_P (k_P+1))

where the sum includes both sides, by summing the triangular tails.
This charges the duplicates inside each group even when the number
of rows in the group is much larger.

## Sharp dependence on the choice of representatives

Take 2s coordinate rows over the binary field, s ≥ 1, and one
outsider z equal to their sum. Order z first, then the rows in
index order. Use two groups of s consecutive rows. Each group
answer consists of z and its first s−1 rows. Thus e = 1 and
both k_P = s−1.

For each nonempty S, F(S) contains z and all but the last row
of S. Always take the lowest index nominating the current label.
After j rounds, 1 ≤ j < 2s, the released set is the first j rows.
All remaining rows nominate row j (numbering from one). At t = s
the residual rank is exactly s = t e, with zero first term in
(1). In contrast, choosing the last row for z lets all remaining
rows nominate themselves in the next round. This is sharpness
for the guarantee with arbitrary representatives. It gives no
lower bound for optimisation or for informed representative choices.

The general linear-comparison problem remains open. The choice
of representatives matters even on this single circuit. Another
limitation is the uniform matroid with a cheap disjoint basis.
Until it is exhausted every remaining row nominates the same
next outsider regardless of representatives.

## Verification

[NominationTail.lean](../../LinearMatroid/NominationTail.lean)
proves the per-round bill from the incidence, persistence and
balance conditions, and the multi-round tail inequality. Rational
weights are represented by repeating groups after clearing
denominators. General weights follow by continuity on the finite
fractional cover polytope. The release implementation and
comparison bills above are mathematical arguments.
[Small binary checks](../../scripts/check_nomination_tail.py)
cover 87,382 round and grouping combinations including overlapping
cyclic groups. They check the nominee identity, (2), (1) and
the sharp examples for s from 1 through 9.
