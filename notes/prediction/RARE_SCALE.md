# A comparison can move many marginals while revealing very few bits

One might try to pay for comparisons from the entropy of the optimum
basis G. Initially there are at most n bits, and the information learnt
by successive adaptive experiments telescopes. Would this give a simpler
route to the [posterior conjecture](POSTERIOR.md)?

**Theorem.** There are distributions on a nested matroid with two
disjoint bases where half the labels have membership probability 1/2,
yet **every adaptive experiment** learns at most

    O(log log n / log n) bits about G per expected comparison.

This order of magnitude is sharp on the example. At the same time a
single comparison earns Ω(n/log n) in expected squared change of the
membership probabilities. A test with a rare positive answer can be
worthwhile because so many labels move together.

This rules out a uniform positive entropy rate while membership
variance remains linear. It places no superlinear lower bound on
optimisation. In fact we first give an upper bound for all matroids
that explains why this family is easy.

## A list of likely answers

Let a list of k distinct bases have probability mass β under any
distribution on orders. One experiment costs k−1 comparisons plus
expected O(n) and identifies G with probability at least β, always
recognising success.

Compare two candidate bases B and H. Choose x in B − H. The fundamental
circuit of x in H contains a y outside the span of B − x. Otherwise it
would span x inside that hyperplane. Thus both B − x + y and H − y + x
are bases. If B is optimal x is cheaper, and if H is optimal y is
cheaper. Use one comparison and discard the contradicted candidate.
Repeat, then [verify](../../THEORY.md#verification-and-sampling) the last
basis. No comparisons are needed to choose the witnesses.

With p the vector of membership probabilities and V = ∑ pₓ(1−pₓ),
**every** zero-one vector b satisfies

    ∑ (bₓ−pₓ)² ≥ (∑ |bₓ−pₓ|)² / n ≥ V² / n.

The second inequality holds coordinatewise before squaring since
both pₓ and 1−pₓ dominate the variance. Thus the gain is at least
β V²/n, even if success always identifies the same answer. One may
fix the verification coins to have at most their average cost under
the prior and to work on every supported input. This gives the
deterministic experiment required by the posterior reduction.

Consequently on any sequence of hard priors in that reduction the
**total mass of the most likely O(n) bases tends to zero**. Small
support need not mean few uncertain labels.

## A staircase at a hidden scale

Take d a positive multiple of four. Use d scales with half lengths
L = d·2^j for 0 ≤ j < d. Let T be the largest L. There are 8T cells
indexed from zero, each containing two labels, so n = 16T. The first
i cells have quota i for every i. Choosing one per cell partitions
the labels into two bases by taking the complement.

Choose L uniformly and independently choose an offset uniformly from

    0, s, 2s, …, (d−1)s,       s = 2L/d.

Starting at the offset, make as many complete blocks of 2L cells
as fit. Use ordinary increasing cell order in the uncovered prefix
and suffix. Process the complete blocks left to right, but inside
each block put the right half before the left half. Always keep
the two labels in a cell in their fixed order. This specifies a
strict cheap-to-expensive order.

Greedy takes both labels in every right half and none in the left
half. Indeed with t cells of the right half processed we need room
for 2t ≤ L+t items. The block then fills its end quota. Each
uncovered cell contributes just its first label. The runs of double
winners determine L and the offset, so all d² answers are distinct.

Cells in [2T,6T) always lie in complete blocks. At any scale their
residues within the block are equally spaced as the offset varies,
half on either side. Thus each of their labels has marginal 1/2
and V ≥ n/8.

## All comparisons are nearly predictable

Use plain increasing cell order as reference. Fix two cells i < j
with gap g. A reversal requires both to lie in one block with its
midpoint in (i,j]. In particular 2L > g. Across the d offsets at
one scale the possible midpoints lie on a grid of spacing s, with
each midpoint determining its offset. At most 1+g/s offsets can
therefore reverse the pair.

Start at the smallest eligible scale, with spacing s₀. Since g < d s₀
and subsequent spacings double, the total number of reversing inputs
is at most d + 2g/s₀ < 3d. Within-cell comparisons never reverse.

## Adaptive experiments do not rescue the entropy rate

Fix the algorithm coins. Follow the reference transcript, pruning
unreachable branches (stop the reference path when no inputs remain).
Let N = d², let cᵢ count inputs first departing at step i, and let
r be the length of this path. Each cᵢ ≤ b = 3d. Write h = ∑ cᵢ.
The total cost NC over the N inputs is at least

    ∑ i cᵢ + r(N−h) ≥ h²/(2b) + h(N−h)/b ≥ hN/(2b).

Indeed the cumulative number departing by step i is at most ib.
The j-th departure thus costs at least j/b, and r ≥ h/b.
The probability u of leaving the reference path is at most 6C/d.

Every input staying on that path has the same transcript. Conditional
on departure there are at most N transcripts. Hence the entropy of
the transcript is at most

    H₂(u) + u log₂ N ≤ u (2 log₂ N + log₂ e),

using u ≥ 1/N when positive. This bounds the information about G.
Average over private coins, which are independent of G. The rate
is O(log d / d) even with adaptive stopping and randomisation.

## One good comparison

Compare cells i = 3T and i+T, using the first label in each.
A reversal is possible only at the largest scale. There it occurs
exactly when i is in the left half. Its probability is 1/(2d).
The answer is determined by G, so this comparison learns
H₂(1/(2d)) = Θ(log d / d) bits, matching the rate bound.

Conditional on reversal the position of i in its block is uniform
on the d/2 equally spaced left-half positions starting at zero.
For at least three quarters of these positions, all T/4 cells
starting at i are still in the losing half. For exact rounding,
the number of grid positions strictly below 3T/4 is ceil(3d/8).
Each of the T/2 labels there therefore moves from probability 1/2
to at most 1/4. Counting just that outcome gives gain at least

    (1/(2d)) · (T/2) · (1/4)² = n/(1024d).

So this prior has an excellent comparison despite the lack of
constant-rate entropy gain. The [hidden pivot](HIDDEN_PIVOT.md)
is a different obstruction, restricting where the algorithm looks.

## Checks

[RareScale.lean](../../LinearMatroid/RareScale.lean) checks the quota
arithmetic, midpoint window, grid and dyadic bounds, adaptive departure
accounting, local probability shift, list elimination logic and a
coordinate inequality giving the list bound at V > n/192. The matroid
exchange proof, probability, entropy and algorithmic composition are
written arguments. [scripts/check_rare_scale.py](../../scripts/check_rare_scale.py) checks
the distribution for d = 4 and 8, including greedy by direct quota
tests and every comparison at d = 4.

[Lists of approximate bases](LOCAL_LIST.md) extend elimination to
Hamming balls when there are small distinguishing sets.
