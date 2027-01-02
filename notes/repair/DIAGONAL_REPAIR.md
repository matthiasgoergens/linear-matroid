# Five recursive calls spend only three cuts

[A later schedule](JUMP_REPAIR.md) uses this same split and lowers the coefficient to √24.

How much can blocks interact before we have to compare their
weights at full resolution? Here is a stronger sufficient condition
for linear comparisons on every input. It uses all four local pools
at a cut and **never solves any of the four pools in full**.

For each b, partition the n labels into blocks of size at most b.
For unions X of whole blocks measure connectivity by

    λ_M(X) = r(X) + r(E−X) − r(E).

Write K(b) for the smallest possible maximum over these unions.
The partitions can be unrelated at different scales. All logs
are binary. Put c = log₂ 3 and H(b) = 1 + log* b.

**Theorem.** Every matroid satisfying, for a fixed C,

    K(b) ≤ C n / [H(b) · 2^(4√(c log₂ H(b)))]     (2 ≤ b ≤ n)

admits exact minimum basis optimisation in expected O_C(n) weight
comparisons on every order. The condition is only on the original
matroid. Structural search is free. Use public tie breaking.

This lowers the coefficient of √log₂ H in the exponent from
[√32](INTERACTION_RATE.md) to **4√log₂ 3**, about 5.04 instead of
5.66. More generally replace H by any nondecreasing rate R ≥ 1
with bounded successive ratios for which instances through size
b cost O(m R(b) log₂(2R(b))) expected comparisons on m labels.
For H use the [general solver](../general/FUTURE_TREES.md).

The [square schedule](LOG_SCHEDULE.md) counted four children.
Here there can be five. The saving comes from tracking an arbitrary
future cut through the recursion, even when that cut separates
labels inside today's blocks.

## 1. Filter all four pools

Work in a current minor N on m labels. Restrict the current root
partition to these labels. Take a maximum block-union cut R,T
of connectivity k in N. In this section R denotes a shore.
On T consider both

    Q = N/R,                U = N* / R = (N|T)*.

Use reversed priorities for U. Carry out the same operations on R
with the shores exchanged. No comparison between blocks is needed
to construct the following pools.

For each block A in T solve Q|A and U|A. Pool the first answers
in P and the second in Z. By the [local cut argument](../cuts/LOCAL_CUT.md)
the optimum of Q lies in P, since dropping competitors preserves
a winner. Each such winner wins in N, since releasing the
contractions can only remove predecessors. Likewise the optimum
of U lies in Z and consists of global losers.

Moving A to the other shore cannot increase connectivity, so

    r_Q(A) + r_U(A)
      = r_N(R+A) − r_N(R) + |A| − r_N(T) + r_N(T−A)
      ≤ |A|.

Consequently |P|+|Z| ≤ |T|, even if they overlap. The ranks of
Q and U sum to |T|−k. Hence

    (|P|−r(Q)) + (|Z|−r(U)) ≤ k.

The two terms are nonnegative. On both shores together the four
pools have total size at most m and total excess at most 2k.

For P take the **dual of Q restricted to P**, namely (Q|P)*,
with reversed priorities. Its rank is |P|−r(Q) because P contains
the full optimum of Q. Independently sample each element at rate p,
recursively solve the sample restriction and apply the
[cheaper-span filter](../sampling/SAMPLE_CUT.md) to the whole pool.
Every rejection is a winner of Q|P, hence a certified global winner.
The expected number of survivors is at most (|P|−r(Q))/p.
Use the same procedure on Z for global losers and on both pools
on the other shore. Each occurrence uses fresh coins. All four
sample calls are minors up to duality.

Contract the certified winners and delete the certified losers.
Make the fifth recursive call on just this residual. Lift its
answer with the contracted winners. All fixings are correct. In
particular a label in two pools cannot be rejected by both filters.
At most 2k labels lie outside the four **full endpoint answers**,
since those answers are disjoint and have total size m−2k.
Equivalently, subtract the distinct rejections from m, using that
total pool size is at least m−2k. Thus

    expected total child size ≤ pm + 2k + 2k/p.                (1)

Only the four samples and the residual recurse. Block solves use
the rate for the current scale. The filters cost expected O(m)
comparisons in total. An empty pool needs no solve.

## 2. Keep the test cut fixed

Fix **any** subset X of the original ground set. At each call
take its trace. Dualising leaves its connectivity unchanged, and
taking minors cannot increase it. On any current ground and any A,

    λ_{N|A}(X∩A) + λ_{N/A}(X−A) ≤ λ_N(X).                    (2)

Indeed add submodularity for A,X and for A,the complement of X.
The left side uses the two intersection ranks and two union ranks
minus 2r(A)+r(E), where E is now the current ground.

Pair the sample from Q on T with the sample from the dual-side
pool on R. Up to duality the first is a minor of N/R and the
second a minor of N|R. Thus their charges sum to at most λ_N(X).
The other two samples have the opposite ordering of the shores,
and cost at most λ_N(X) again. The residual costs at most λ_N(X).
**This is pointwise**, including all sample and filter outcomes.
Inductively the sum of the charges at depth j is at most
3^j λ_M(X). This also holds if a call starts in dual orientation.

The maximum cut of one child may disagree with the maximum cut
of another. Taking maxima before applying (2) would be unsafe.
To avoid that problem, fix the root partition intended for depth j.
Choose X by fair independent coins on its blocks. In any node a
maximising union A of the traced blocks has

    λ(A) ≤ λ(X) + λ(X △ A).

Connectivity is symmetric submodular and vanishes at the empty
set. Posimodularity bounds the sum on the two set differences by
the sum on the two original sets, and subadditivity bounds the
connectivity of their union. This gives the triangle inequality
for symmetric difference used here. Toggling A preserves the law
of X in the node. Coins are for analysis only, drawn after fixing
the entire recursive tree. Therefore for the optimal partition
at size b_j,

    sum of the local maxima k at depth j ≤ 2 · 3^j K(b_j).      (3)

There is only **one** factor two, regardless of depth. Nothing
requires a later block to be contained in one shore of an earlier
cut. This is the distinction from just applying the
[diagonal cut lemma](../cuts/CUT_DECAY.md#opposite-sides-different-directions)
to independently optimised cuts.

## 3. Schedule

For any finite list of block sizes b_j and sampling rates p_j,
write W_j for expected total live size at depth j. Equations (1)
and (3) give

    W₀ = n,   W_{j+1} ≤ p_j W_j + 8 · 3^j K(b_j)/p_j.           (4)

At the final depth solve directly. A sample or residual may equal
its parent, but the depth always advances.

Here are details for the general rate R, normalised to start at
one. Set

    x_j = (c/4)(j+√j)²,      Δ_j = x_{j+1}−x_j,
    p_j = 2^(−ceil(Δ_j)−1),  y_j = x_j + 2Δ_j + cj + 6.

Use the largest b_j ≤ n with

    R(b_j) ≤ max(1, 2^x_j/(j+1)^6).

Stop and solve directly at b_j = n. This eventually occurs.
At every nonterminal depth,

    K(b_j) ≤ C' n 2^(−y_j).                                   (5)

Indeed log₂ R(b_j) = x_j − 6 log₂(j+1) + O(1) for large j by
bounded successive ratios. The log of the denominator of the
hypothesis is therefore

    x_j + 2cj + 2c√j − O(log₂(j+1)),

since 4√(c x_j) = 2c(j+√j). Meanwhile
2Δ_j = cj + (3c/2)√j + O(1). The positive difference eventually
absorbs all logarithmic terms. Increase C' for the finitely many
early depths, using K ≤ n even at b_j = 1.

Substitution in (4) gives W_j ≤ max(1,C') n 2^(−x_j) by induction.
The first term takes at most half the next allowance. The second
uses 1/p_j ≤ 4 · 2^Δ_j and 3^j = 2^(cj), so also takes at most
half. At each depth, including the terminal one, the comparison
bill is O(W_j R(b_j) log₂(2R(b_j))). Its sum is O_C(n) since
x_j = O((j+1)²) and the sixth power leaves a summable sequence.

## Limits and verification

This improvement uses the structure of block cuts. It does not
improve the schedule for arbitrary black-box predictors. The
half-rank uniform matroid still has K(b) ≥ n/2−b for small b,
though selection solves it in linear comparisons. A possible
further saving is to share work between the two opposite orders
of the shores, or avoid charging the whole residual cut again.

[Lean](../../LinearMatroid/DiagonalRepair.lean) checks the test-cut
inequality from submodularity and the child rank bounds, symmetric
difference and averaging, the five-child charge and level arithmetic,
and the volume estimate with denominators cleared. The
[pool containment](../../LinearMatroid/LocalCut.lean),
[two excesses](../../LinearMatroid/CutDecay.lean) and
[minor monotonicity](../../LinearMatroid/ScaleRepair.lean) are
separate lemmas. The algorithm, sampling argument and asymptotic
schedule above are written proofs.

[The split check](../../scripts/check_diagonal_repair.py) uses full
orders as test oracles on random binary matroids. It checks both
sets of certified labels, solves the residual, and tests both
diagonal inequalities and the residual inequality at every subset.
The fixed seed covers 1,000 splits, including three with overlapping
pools, and 125,396 test cuts. It does not test asymptotic costs.
