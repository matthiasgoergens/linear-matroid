# Approximate sample counts suffice even on occasional success

[Calibrating the block capacities](CLONE_SAMPLE.md) makes any fixed positive sampling density suffice at total absolute error below 0.348 times sample size.

A single misplaced unit can break the [face decoder](FACE_WIDTH.md).
We can avoid decoding the face entirely. Use only the answers **on
the sampled labels**, giving each an inverse probability weight.
With fresh samples, we can tolerate both count errors and failures
that the solver does not recognise.

## A sufficient condition for general expected linearity

Take any matroid partitionable into two bases on n labels, n > 0.
Use [half votes](HALF_VOTES.md). Freeze one copy of every unsampled
label, and let c(S) give the optimal counts on the sample S. They
are 0, 1 or 2. The order is arbitrary, strict and fixed throughout.

Choose fixed constants p₀, δ > 0 and a > 0.652. On each input allow
a preparation choosing independent inclusion rates pᵢ in [p₀,1].
The preparation may itself compare keys and use random coins. Draw
S by fresh coins. Guess counts dᵢ in [0,2] on S. No feasibility or
integrality required. Put

    m = Σᵢ pᵢ,       D = Σ_{i in S} |dᵢ − c(S)ᵢ| / pᵢ.

**It suffices to achieve Pr[m − D ≥ a n] ≥ δ** in expected O(n)
comparisons on every input, counting preparation. The probability
includes all randomness. For example, sample three quarters
independently. Absolute count error at most 0.07n on just one
percent of runs suffices, because 0.75 − 0.07/0.75 > 0.652.
A second option is to always include a chosen 70% of the labels
and sample the rest at 10%. Errors on that last group cost ten
times as much. The algorithm may see the entire sample.

More generally for any a in (0,1] the hypothesis gives a full
membership predictor with expected Hamming error at most

    ((1−a)/2 + ε)n

for any fixed ε > 0 in expected O(n) comparisons. Constants may
be very large. For a > 0.652 choose ε sufficiently small, apply
[shared padding](../structure/SHARED_PADDING.md) with sufficiently
many repetitions and then [ticket replay](../repair/TICKET_REPLAY.md)
at error 0.174. This is a conditional reduction. We do not yet
have a general sample solver meeting the hypothesis.

## Why sampled counts predict the original answer

Let gᵢ be +1 for a winner and −1 for a loser. Condition on the
preparation. Write vᵢ(S) = c(S+i)ᵢ − 1, ignoring i's own coin.
The deterministic half-vote inequality gives

    Σᵢ gᵢ vᵢ(S) ≥ |S|.

Pairing the two settings of each coin therefore gives

    X = Σ_{i in S} gᵢ (c(S)ᵢ − 1) / pᵢ,      E X ≥ m.           (1)

The unsampled votes never need to be computed. Flipping one coin
changes X by at most 2/p₀. Indeed refreezing one label at one copy
either leaves the optimum unchanged or moves one unit between that
label and one other, by [refreezing](HALF_RELEASE.md#why-this-is-an-excess).
The absent contribution is already zero at count one. Thus
Var X ≤ 4n/p₀² by exposing the independent coins and summing the
variances of the martingale differences, each bounded in absolute
value by 2/p₀. For every fixed η > 0,

    Pr[X < m − ηn] = O(1/n).

The prediction score replacing c by d loses at most D pointwise.
Consequently with probability at least δ − O(1/n) the weighted
prediction scores at least (a−η)n. This argument allows the errors
and even the success event to depend arbitrarily on the sample.

## Turn large weights into ordinary predictions

A positive score for large votes does not immediately give the
same score for membership masks. Use T groups of B independent
runs each, with both parameters constant. We will select **one
run per group** using validation. First consider any fixed choice
of these T indices. Average the signed predictions using zero on
absence, and clip each coordinate to [−1,1]. Let

    Mᵢ = (1/T) Σⱼ 1[i ∈ Sⱼ] / pᵢⱼ,      R = Σᵢ (Mᵢ − 1)₊.

Clipping loses at most R in score. Condition only on the
preparations, which can all be run before the samples. Each Mᵢ
has mean one and variance ≤ 1/(Tp₀). The Mᵢ are independent
across labels under this conditioning. Hence

    E R ≤ n/√(Tp₀),       Var(R | preparations) ≤ n/(Tp₀).

The conditional mean satisfies the same upper bound. Choose
T = ceil(1/(p₀η²)) making it ≤ ηn. For any fixed indices the
chance R > 2ηn is O(1/n). Take a union bound over B^T choices.
Thus for large n **every selection simultaneously** loses at most
2ηn except with probability ≤ η. We need never enumerate the choices.
This avoids assuming that success preserves independent inclusion.

For large n each run has probability at least δ/2 of weighted score
≥ (a−η)n by (1) and the error bound. Choose
B = ceil((2/δ) ln(T/η)). Except with probability ≤ η every group
contains such a run. Estimate all BT weighted scores to within ηn
simultaneously with failure probability ≤ η by testing uniform labels
with replacement. One test compares a label to all others, then
computes its true sign by a greedy rank increment. Reuse the sign
in every score. The normalised summands are bounded by 1/p₀, so
ceil(BT/(p₀²η³)) independent tests suffice by variance and a union
bound. Keep the highest estimate in each group.

Outside the three exceptional events the clipped score is at least
(a−5η)n. Round coordinate z independently to a sign with mean z.
The expected score is at least (a−11η)n since every rounded score
is ≥ −n. Choose η small enough and sort bounded small instances
directly. A sign score of z means exactly (n−z)/2 wrong bits.
For large inputs the number of sample solves grows only as
O((T/δ) log(T/η)). The size cutoff from the simultaneous bound
can still be enormous.

## Exactly s sampled labels

Uniform subsets of any fixed size s ≥ p₀n also work, taking
m = s and pᵢ = s/n. To see this let bₛ be the expected **unweighted**
sample score. For s < n let v be the mean signed vote of one
uniform outside label when added. The all-vote inequality and
double counting a marked member of a uniform (s+1)-subset give

    s ≤ bₛ + (n−s)v,       (s+1)v = bₛ₊₁ ≤ bₛ + v + 1.

The last one is the one-unit move bound on the other labels.
Eliminating v gives n bₛ ≥ s² − (n−s), also true at s = n.
Thus E X ≥ s − (n−s)/s. On disjoint parallel pairs the unweighted
mean is exactly s(s−1)/(n−1) for n ≥ 2, since both ends must
appear to contribute. The leading term cannot be increased.

For concentration expose a sample without replacement. Couple
two choices of the next label by transposing those labels in the
remaining random permutation. The final subsets differ by at most
one swap, hence weighted scores differ by at most 4/p₀. This still
gives variance O(n). For R expose T such permutations. One swap
changes R by at most 2/(Tp₀), so its variance is also O(n).
The individual Mᵢ moment bounds are unchanged. This proves the
same transfer since the O(1) mean loss fits inside ηn for large n.

[Lean](../../LinearMatroid/SampleScore.lean) checks the coin identity,
robustness, clipping and layer arithmetic. The probability bounds
and algorithmic reductions are written arguments. The [checker](../../scripts/check_half_votes.py)
tests the nonuniform identity, release sensitivity and every sample
size on all 405 labelled binary six-element rank-three matroids
partitionable into two bases, fixing the order by relabelling.
