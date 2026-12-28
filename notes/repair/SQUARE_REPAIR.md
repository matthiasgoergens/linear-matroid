# Repairing a prediction with one shared random minor

[Thinning the sample](THINNED_SQUARE.md) raises the fresh prediction
threshold to 5/32 of all membership bits.

[Stopping at the error density](SAMPLE_POTENTIAL.md) gives expected
O(n + kL (1 + log₂ min(L,n/k))) comparisons for a single prediction.
A harmonic identity limits adaptive sample sizes in the empty-mask
recursion even on uniform matroids.

[Repair at increasing radii](RADIUS_REPAIR.md) gives expected linear
comparisons for matching and linkage networks with controlled growth.
The graph condition only concerns the original presentation. Each
recursive minor can use a larger radius.

[Batch correction](../batches/BATCH_CORRECTION.md) uses just two arrows for
many predictions sharing one weight order.

[Changing the terminal solver](REPAIR_FRONTIER.md) improves the single-use
bound to O(n + k b log₂(2b)) with b = 1 + log₂(1 + log₂ n).

Let B be **any** predicted subset of an n-label matroid. It can be
dependent and of the wrong size. Write G for the minimum basis and
k = |B △ G|. For n ≥ 2 we can recover G exactly using

    O(n + k log n (1 + log log n))

expected weight comparisons on every order. The algorithm never needs
k. This saves one factor of 1 + log log n over [alternating
repair](REPAIR.md). For one prediction on the original input it
suffices to have expected k = O(n/(log n (1 + log log n))) and
expected linear preparation cost. For example, the [local cut](../cuts/LOCAL_CUT.md)
prediction with K misses and e local misses can simply be repaired at
k ≤ 2(K+e). The local solvers need no guarantee on other minors.

The idea is to solve one random minor and use it twice. Its unexpected
winners are settled in one larger problem, its unexpected losers in
another. The four recursive calls together pay for each kind of error
at most twice in aggregate. Individual labels need not obey that bound.

## Four corners

Call B the rows and X = E − B the outsiders. For A ⊆ B and C ⊆ X write

    F(A,C) = minimum basis on A ∪ C after contracting B − A.

Only the free labels are returned. In particular an arbitrary dependent
set can be contracted. We never assume the contracted labels themselves
belong to a basis. Let S ⊆ B and T ⊆ X be independent Bernoulli samples
of rate p. Compute the following corners in dependency order.

    F₀ = F(S,T)  →  F₁ = F(B,T)
         ↓               ↓
    F₂ = F(S,X)  →  F₃ = F(B,X) = G

A horizontal step releases rows. A vertical step restores outsiders.
Each step gives both safe fixings and a bound on what remains to solve.

**Restore outsiders.** With A fixed, the upper problem is a restriction
of the lower. Test all outsiders against the upper optimum in the lower
matroid. An outsider spanned by strictly cheaper upper winners loses
below. Keep the rest. Also delete every row that lost above, since
more competitors cannot restore it.

**Release rows.** With C fixed, the left problem is a contraction of
the right. Apply the same filter in the reversed dual of the right
problem, using the complement of the left answer *inside its own
ground*. All rows failing that filter win on the right. Contract them.
Also contract every outsider that won on the left, since releasing
rows only shrinks its greedy predecessor set.

Each arrow uses [set extrema](../../THEORY.md#verification-and-sampling)
and a scan in expected O(n) comparisons. Apply the filters in the
indicated corner matroids before making extra fixings. For F₃ use
both incoming sets of conclusions. They agree wherever they overlap
since all are true of G. At each corner contract the certified winners,
delete certified losers and recurse on the live labels with prediction
B restricted to them. Add the fixed winners back to get the full corner
answer. This is exact by induction, using sorting at height zero.

## Where the error goes

Write aᵢ = |Fᵢ − B| and bᵢ for the number of free rows absent from Fᵢ.
Use a,b for the final corner, so k = a+b. The actual error counts
of the four recursive calls are

| corner | unexpected winners | unexpected losers |
| --- | ---: | ---: |
| 0 | a₀ | b₀ |
| 1 | a₁ − a₀ | b₁ |
| 2 | a₂ | b₂ − b₀ |
| 3 | a − a₂ | b − b₁ |
| total | a + a₁ | b + b₂ |

Indeed, the filters only fix correctly predicted labels. The other
fixings remove exactly the errors displayed as subtractions. For
example, all a₀ unexpected winners are fixed at corner 1. They need
not survive to the global answer.

Restoring outsiders cannot decrease their winner count. Rank cannot
drop and the number of winning rows cannot rise. This proves a₁ ≤ a.
The reversed dual gives b₂ ≤ b. In the other direction old outsider
winners persist on releasing rows and old row losers persist on
restoring outsiders. Thus a₂ ≤ a and b₁ ≤ b as well. The table
bounds total child errors by 2k **pointwise**.

## Sizes and cost

On a vertical arrow each outsider survives the filter independently
of its own inclusion coin, in the sense that changing just this coin
leaves its survival unchanged. The sampled basis spans each sampled
prefix. Thus p times the expected survivor count equals the expected
number of sampled outsider winners, at most a. Condition only on the
row sample when needed. The dual argument on horizontal arrows gives
at most b/p expected surviving rows per arrow. No independence between
the four filter outputs is used.

The first child has |S|+|T| labels. The next two together pay at most
another |S|+|T| plus their incoming survivor counts. The last pays at
most its two incoming survivor counts. Total expected child size is

    m ≤ 2pn + 2k/p.

Use the same scale sequence as in alternating repair. Fix
L = 2 ceil(log₂ n) from the original input, D₀ = 2 and Dⱼ₊₁ = Dⱼ².
Choose the least h with Dₕ ≥ L. At height j+1 set p = 1/(4Dⱼ).
Use fresh samples inside each child. In units paying at most one
per current label for all four filters and L/2 per sorted label,
a height-j call of size N and error k costs in expectation at most

    (2 + L/Dⱼ) N + cⱼ L k,      c₀ = 0,    cⱼ₊₁ = 2cⱼ + 24.

The base case follows by mergesort. With D = Dⱼ < L, the next cost
is at most

    N + (2 + L/D)(N/(2D) + 8Dk) + 2cⱼ L k.

The coefficient of N is at most 2 + L/D². The new error charge is
at most 24Lk. Since cₕ = 24(2ʰ − 1) and 2ʰ = O(1 + log L), this
proves the claim. As usual one can cap the cost by sorting on budget
exhaustion at O(n log n) comparisons and apply Markov's inequality.

## Fresh predictions allow more errors

Suppose every minor admits an expected linear comparison algorithm
that predicts a subset with an expected fraction of wrong membership
bits bounded by a fixed constant

    δ < 3 − 2√2 ≈ 0.085786.

**Then exact Las Vegas optimisation takes expected linear comparisons.**
This includes rank-sized guesses with expected misses at most n/24,
since each miss gives two wrong bits. The [previous sufficient
condition](PREDICT.md) was n/96 misses. The new condition still
needs a predictor, and this is open in general.

Use a single square per node and get a fresh prediction on each
recursive call. Conditional on the parent and its prediction, let
v ≤ 1/2 be the outsider sample rate. Count just the live outsider
labels across children.

* The two upper corners have 2|T| − a₀ live outsiders in total.
* The lower corners receive the two vertical survivor lists. At the
  last corner we also fix a₂ outsider winners. They all occur on
  its survivor list because they win globally.

Thus the expected number of live outsider labels is exactly

    2v |X| + E[(1/v − 1)a₀ + a₁/v − a₂]
      ≤ 2v |X| + (2/v − 2)a.

Here a₀ ≤ a₂ and a₀,a₁ ≤ a. The coefficient 1/v − 2 remaining
on a₀ is nonnegative. Dualising gives the row bound
2u |B| + (2/u − 2)b for an independent row rate u ≤ 1/2.
Different rates may be useful for asymmetric errors. Each rate must
be chosen before drawing the samples. The estimate does not require
knowing the errors.

Set both rates to p. Averaging over predictions, expected total
child size is at most

    [2p + (2/p − 2)δ] n.

At p = 1 − 1/√2 this factor is strictly below one under the stated
condition. A nearby fixed rational rate works by continuity. For
instance p = 2/7 gives factor 4/7 + 5δ, at most 83/84 for n/24
misses.

As in the [prediction recursion](PREDICT.md), define all descendant
inputs using the mathematical answers and independent randomness,
before executing the four dependent solves. Conditional contraction
makes the total expected size summable over depths, hence there are
almost surely finitely many nonempty calls. Skip empty calls. On
each finite tree the four-corner proof gives exactness. Expected
local comparison costs sum to O(n).

## Checks

[SquareRepair.lean](../../LinearMatroid/SquareRepair.lean) checks winner
and loser persistence, cancellation over lists, the outside error
bound for arbitrary predictions, and the size and cost recurrences,
including the refined directional charge and the rational-rate margin.
[Repair.lean](../../LinearMatroid/Repair.lean) supplies the biased filter
bound. Duality, assembly of the four minors and asymptotic analysis
are written arguments. [The reference check](../../scripts/check_square_repair.py)
uses direct rank scans in place of fast set extrema. It checks all
corner fixings, sizes, error totals and answers on 1,000 recursive
binary and Vámos cases and all 8,192 prediction/sample choices across
two six-label examples.
