# Widen count predictions before paying for the full problem

[Retirement](RETIRE_VOTES.md) gives both minority-sensitive bounds for arbitrary frequencies.

[Minority-sensitive recovery](ROW_VOTE.md) replaces total occurrences by minority mass plus m for regular ordinary rows.

[Bracketing hidden prices](PRICE_BRACKETS.md) extends the square-root reduction to competing teams and projected sums of submodular functions.

Consider V occurrences of m distinct keys in an arbitrary matroid,
with public tie breaking. Use the same model as [row sampling](../batches/ROW_SKETCH.md).
We pay separately for comparisons of keys and for total ground size
sent to an ordinary exact matroid solver. The solver may get new
matroids with public tie breaks. All bounds are in expectation on
each fixed order. Unweighted work is free.

**Batch consequence.** For any batch of matroids on subsets of m keys,
one occurrence per key per matroid, all canonical minimum bases can
be found at cost

    O(m log₂³(2+V/m)) extra comparisons,
    O(√(mV)) ordinary solver volume.                             (1)

This removes a logarithm from the [previous volume bill](../batches/UNION_CHARGE.md#1-dense-batches).
It also works with V replaced by total rank R for R ≥ m. In particular
a linear ordinary solver implies O(√(mV)) expected comparisons on these
batches, since log₂³(2+x) = O(√x) for x ≥ 1. The converse uses one row.

For arbitrary repetitions within rows put aᵢⱼ equal to the number of
occurrences of key i in row j. We can replace the solver volume in (1) by

    O(Σᵢ √(Σⱼ aᵢⱼ²)).                                          (2)

This allows a few heavy keys. A key of multiplicity d concentrated in
one row costs d, while d appearances in distinct rows cost √d. Any
direct-sum decomposition gives rows. With one connected matroid the
bound can still be V. Thus this settles the converse question for
a subclass of [repeated-key inputs](../boundaries/KEY_WINDOW.md).

## A repair lemma with individual error scales

Let cᵢ count the wins at key i. Give an integer forecast gᵢ clipped
to its possible range and a positive integer width wᵢ. Write

    D = Σᵢ wᵢ,    Q = Σᵢ (cᵢ−gᵢ)²/wᵢ.

The algorithm uses neither Q nor the true counts. Recover all answers
with O(D+Q) ordinary volume and O(m log₂²(2+V/m)) extra comparisons.
In particular 𝔼 Q ≤ D suffices for expected O(D) volume. No independence
between errors is needed. With total mean squared error at most W use
common width max(1,⌈√(W/m)⌉) for O(m+√(mW)) expected volume.

Use the [symmetric copies](COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies)
of the grouped rank. Its winners at each key form a prefix of length
cᵢ. Exact counts identify the original refined basis by minimising
total public tie cost among bases with these counts. The true key
contribution is constant on that set and the refined optimum unique.

At stage j, s = 2^j, keep free the copies between the prefix lengths
gᵢ−s³wᵢ and gᵢ+s³wᵢ, clipping both endpoints. Contract the shorter
prefix and delete the tail beyond the longer. Stop at the first J
with 8^J D ≥ V, using **all copies free** at that stage. The stage
volume N is always at most 2s³D. If J = 0 solve directly.

An answer to a stage is a mask on the full set. Include every
contracted copy, even in a dependent contraction, exclude deleted
copies and solve the free minor exactly. It need not lift to a basis.
At most

    Σᵢ max(0, |cᵢ−gᵢ| − s³wᵢ) ≤ Q/s³

forced bits are wrong. This also holds at the final stage. Its mask
is within twice this number of bit changes of truth. To see this,
first force just the correct bits. The original optimum is feasible
and remains optimal on the rest. Now contract each wrongly included
copy or delete each wrongly excluded one in turn. A contraction can
only remove other free winners, and removes at most one if the copy
was losing, by the rank change. A deletion is dual. Each step thus
costs at most two changed bits, including the bit forced.

## Two squares at each expansion

Pay for stage zero directly. For j ≥ 1 predict on the new free set
by restricting the previous lifted mask. The error k is at most
32Q/s³ by the triangle inequality and nesting of the forced sets.
Use two levels of [square repair](REPAIR_FRONTIER.md#a-black-box-repair-calculation),
both at p = 1/s², then pay the ordinary solver for the leaves.
In a single level expected total child size is at most 2pN+2k/p,
and total child errors with restricted predictions are at most 2k.
Consequently the two levels send expected volume at most

    4p²N + 4k + 4k/p ≤ (8D + 256Q)/s.

The sum is geometric. A single square with this choice of p would
still cost order sD from the volume term. The extra level is what
lets both terms decrease. Each stage has constantly many filters,
each with O(V) set extrema and pair requests on at most m keys,
so costs O(m log₂(2+V/m)) expected additional comparisons by
[batched maxima](../../THEORY.md#verification-and-sampling).
Comparisons within keys are public. There are O(log₂(2+V/m))
stages since D ≥ m. The final answer is exact for every forecast.

## Sample rows, including rows with repeated keys

While the live volume exceeds m, sample whole rows independently with
probability 1/2. Solve this subbatch recursively. Double the sampled
winning counts and clip. Conditional on the instance before sampling,
if row j has cᵢⱼ actual wins at key i, the estimate before clipping is
unbiased with variance Σⱼ cᵢⱼ². Sampling a row does not change its
own answer. Put wᵢ = ⌈√(Σⱼ aᵢⱼ²)⌉ on the currently present keys.
Then 𝔼 Q ≤ D and D ≤ 2Σᵢ √(Σⱼ aᵢⱼ²). Apply the repair lemma.
At volume at most m use a direct solve.

At depth t the expected sum of squares for each i is at most 2^(−t)
times its initial value, taking absent calls as zero. Jensen thus
sums the repair volumes geometrically. For the bottom solve charge
at most m once, covered by (2) at the root.
The expected number of nonterminal stages of row sampling is
O(log₂(2+V/m)) by summing min(1,V/(m 2^t)). Each has at most the
root comparison budget for a single repair lemma, by monotonicity
up to constants of u log₂²(2+V/u) for 0 < u ≤ m (replace 2 by 8
for literal monotonicity). This proves (1) and (2).

For the rank version of (1) use [shared key thinning](../batches/ROW_SKETCH.md#from-incidence-count-to-rank)
before the volume algorithm. At depth t the expected number of keys
is at most m/2^t and expected filtered volume at most 2R. Cauchy–Schwarz
sums the volume costs to O(√(mR)). For the extra comparisons use the
concave perspective u log₂³(32+V/u), increasing in both arguments.
Indeed log₂³(32+x) is concave for x ≥ 0 and positive at zero.
Jensen and log₂(32+2R 2^t/m) ≤ t + log₂(32+2R/m) give the claimed
sum, absorbing the thinning filters.

## Three forecasts can replace a second-moment guarantee

Suppose instead that each key has a **known** positive integer
scale wᵢ bounding its expected absolute error on each input.
Take three independent runs and the coordinatewise median. For errors
a,b,c in one coordinate, at least two absolute errors are at least
the absolute median error. Hence

    median(a,b,c)² ≤ |ab| + |bc| + |ca|.

Independence across runs bounds the expectation by 3wᵢ². Apply
the repair lemma with those same scales for O(D) ordinary volume.
This does require per-coordinate bounds. An aggregate expected error
alone need not control the sum of squares at the chosen widths.

## A sufficient approximation problem

For any grouped matroid, suppose we can predict counts with
𝔼 Σᵢ (cᵢ−gᵢ)² = O(V) using O(√(mV)) extra comparisons and ordinary
volume. Then an ordinary linear solver implies the square-root bound
on every repeated-key input. No signed rank formula is required.
More generally O(V x^(1−2δ)) suffices for the power bound V/x^δ
with x = V/m and 0 < δ ≤ 1/2, at that same preparation budget.
This is a mean squared error on a fixed order over the algorithm's
randomness. Accuracy on average over a convenient input law does
not suffice. We do not know such a predictor for arbitrary groupings.

[Lean](../../LinearMatroid/CountBands.lean) checks the scalar tail
bound, movement arithmetic, two-square expansion and geometric bill.
The matroid, probabilistic and summation arguments are written proofs.
The [small-instance check](../../scripts/check_count_bands.py) tests
the lifted mask and movement bounds for all 42,500 nested choices
of forced bits on all four-label matroids in fixed label order,
including 18,400 dependent initial contractions.
