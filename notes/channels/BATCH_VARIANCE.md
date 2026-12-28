# Sum the variance drops across a batch of levels

**Theorem (written proof).** For every matroid on n labels a Las
Vegas algorithm finds a minimum basis with expected comparison cost

    O(n √L),       L = 1 + log₂ n,

on every input. Break ties by public ID. All structural searches
are free. The algorithm uses minimax on comparison trees and has
no claimed efficient RAM implementation.

The [random epoch lemma](RANDOM_EPOCH.md) combines rare-bit
amplification with [growing Gaussian blocks](GROWING_BALLS.md).
Postponing repair lets us spend errors in proportion to the number
of labels removed. The [earlier argument](MASK_UNION.md) used a
cubic variance threshold and gave O(n L^(2/3)).

[Adaptive stopping paths](STOPPED_PATHS.md) give a second proof
using every level, and a transfer theorem for stronger local estimates.

## 1. Induct on an approximate answer

For any prior on strict orders let pᵢ be the membership probabilities
of the true optimum. Put

    W = n + ∑ pᵢ(1−pᵢ),     b = log₂(2L),   F(L) = √L,     δ = 1/64.

We prove by strong induction on n that for every such prior a predictor
returns a subset with at most δn expected wrong membership bits and
uses at most C W F(L) expected comparisons for an absolute C. Both
expectations are under the prior. The subset need not be a basis.
Empty problems are free. Sort below a fixed size threshold.

Conditioning on T saves E∑(Pr[i wins | T]−pᵢ)² in W. Once the
pieces are known the conditional potentials add over disjoint
pieces. Changing the answer by e expected membership bits costs
at most e in W since x(1−x) is 1-Lipschitz. All conditional trees
may ignore additional comparison outcomes. Histories of probability
zero can use any finite fallback.

## 2. Learn exactly as many levels as the entropy allows

Let k = ⌈√L⌉. Bisect the true order by count, and let T_j
be the ordered label sets at depth j, determining all earlier sets.
Stop at the first d ≤ k with H(T_d) ≥ n, or at k if none exists.
The depth is a deterministic function of the prior. Since each
level adds at most n bits, H(T_j) ≤ 2n for every j ≤ d.

Any one such T_j can be obtained for O(n) expected comparisons.
Use the [anchor procedure](SUBSORT.md) with
maximum bucket size a = ⌈n/2^j⌉ and sample rate 1/a. After sorting
anchors and locating nonanchors, each anchor has a known exact
position. The required boundaries are fixed by count and spaced
at least a−1 apart. In a gap of size g there are at most
1+g/(a−1) requested cuts. Use linear selection per cut and assign
the resulting pieces and anchors to their buckets. This costs
O(g+g²/a) for a ≥ 2, with linear total expectation as before.
For a = 1 all labels are anchors. The result is exactly T_j.

If d=k, learn T_k and predict on its ordinary ordered slices
under the priors conditional on T_k. Their log sizes including the
additive one are at most L−k+1. The difference F(L)−F(L−k+1)
is bounded below by a positive constant for large L by the derivative.
Expected child potentials sum to at most W and their error budgets
sum to δn. Thus we save Ω(Cn) against C W F(L), paying only O(n).

## 3. If the entropy budget fills up early

Suppose H(T_d) ≥ n. At each level j < d, condition on T_j alone.
Every size-m piece is its ordinary interval minor. Its optimum is the
restriction of the true basis, by greedy. Write A for the early half,
θ = H(A)/m in this conditional prior, and g for the expected sum of
squared changes of its membership marginals on learning A. Sums over
nodes below include expectation over T_j. The chain rule gives

    ∑ mθ ≥ n,     ∑ m = dn ≤ kn.

Discard nodes with θ < 1/(4k) from this accounting, losing at most
n/4 entropy. Call a remaining node informative if

    g ≥ c m θ²,

where c is the small constant from [the epoch lemma](RANDOM_EPOCH.md).

**Informative nodes carry at least n/4 bits.** The entropy cutoff gives

    ∑ g ≥ Ω(n/k)

over these nodes, since θ ≥ 1/(4k) on each. Learning T_{j+1}
instead of just a local A can only increase the expected squared
change conditional on T_j. The node coordinates at a level are
disjoint. The total variance drop on learning T_d therefore pays
the entire sum by telescoping along the nested information T_j.
Learn just T_d and predict on all its slices conditionally. The saving
is Ω(C F(L)n/k) = Ω(Cn), again against O(n) overhead. The errors
add over the slices. No intermediate transcripts need to be reproduced.

**Otherwise** the remaining noninformative nodes carry at least n/2
bits. Choose one fixed j < d at which they carry at least n/(2k)
bits in expectation. Learn T_j. Predict recursively on all other
pieces. On these selected nodes use the following procedure.

## 4. Spend errors only on labels that leave the recursion

At a selected node apply the [epoch lemma](RANDOM_EPOCH.md) to
choose between an exact split and a partial prediction. This costs
O(m + b u) since log₂(2/θ)=O(b). For a
split recurse on the two halves under their conditional priors.
For a partial prediction sort the small blocks, fix the u selected labels
to their predicted memberships and predict on the remaining minor,
conditioning on the state and the small answers.

Compare first to a hypothetical output with the exact residual optimum.
The lemma bounds its expected error by δ E u, including
displacement on residual labels. By the triangle inequality the
recursive prediction adds at most δ(m−E u) on average. Hence δm
suffices. In both cases all recursive calls are strictly smaller,
including when j=0 and the selected node is the entire input.

By total variance and the Lipschitz bound, the expected sum of
child potentials is at most the node potential minus (1−δ) E u.
Indeed removing u coordinates saves at least u, and switching to
the residual optimum costs at most δ E u on average. Across the selected level,

    ∑ E u ≥ Ω(∑ E[m θ]) ≥ Ω(n/k),

using the entropy mass of that level. Thus the
saving is at least Ω(C F(L)n/k). Since
F(L)/k tends to one, half the saving covers the O(n)
selection and partition overhead for large C. The other half,
Ω(C F(L) ∑ E u), covers O(b ∑ E u) for sorting since b=O(F(L)).

All constants in the overhead are independent of C. Choose the
size threshold large enough for the asymptotic estimates, then C
large enough for these overheads and the base cases. This closes
the induction without repairing any intermediate predictions.

## 5. Convert to an exact worst-input algorithm

The transfer in this section works for any nondecreasing F ≥ 1
with the corresponding prior predictor cost and error guarantees.
For the improved factor see [the ramp transfer](../general/CHANNEL_RAMPS.md#5-global-time-in-the-comparison-model).

For a fixed matroid use the finite comparison game with loss

    comparisons / ((5/4) C F(L)) + wrong bits / δ.

For each prior the predictor has mean loss at most 2n since
W ≤ 5n/4. Repeated queries can be pruned and random trees averaged.
Finite minimax gives a random predictor with expected loss at most
2n on **each** order. In particular it costs O(n F(L)) and makes at
most n/32 expected bit errors on every order.

Now use the [shared-sample square](../repair/SQUARE_REPAIR.md#sizes-and-cost)
at rate 1/4, with a fresh predictor at every exact optimisation call.
If e is the prediction error, the four exact children together have
expected size at most n/2 + 8e conditional on the prediction. Thus
their unconditional expected total size is at most 3n/4. Each child
has at most n labels. The filters cost O(n) expected comparisons by
[set maxima](../../THEORY.md#verification-and-sampling). The expected
total sizes decay geometrically, even though an individual child
may have the original size. As in [fresh repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors),
define dependent subproblems by their mathematical answers and use
fresh randomness. The tree is almost surely finite and on every
finite tree the returned basis is exact. Monotonicity of F gives
O(n F(L)) expected comparisons in total.

The general linear bound remains open. The quadratic variance threshold
still costs a factor k in combining informative nodes.

## Checks

[GrowingBalls](../../LinearMatroid/GrowingBalls.lean) checks the doubled
cap, arrival arithmetic, choice of side for charging, growth alternative,
finite averaging and entropy bookkeeping. [HeatWindows](../../LinearMatroid/HeatWindows.lean)
checks inequalities for the earlier tapered profile. The Gaussian
interpolation, continuous averaging and adaptive entropy argument
remain written proofs.
[MaskUnion](../../LinearMatroid/MaskUnion.lean) checks the amplification
inequality for rational probabilities.
[CountNoise](../../LinearMatroid/CountNoise.lean) checks the fluctuation
charge, distance-weighted boundary bound, signed gap and cubic cutoff.
[MaskScale](../../LinearMatroid/MaskScale.lean) checks the deferred error
and final contraction arithmetic.
[ScoreWindows](../../LinearMatroid/ScoreWindows.lean) checks the cut, price
and one-fixing inequalities. [SquareRepair](../../LinearMatroid/SquareRepair.lean)
covers the shared-sample accounting. The full probabilistic argument,
minimax and asymptotic analysis remain written proofs.
