# Gaussian prices for overlapping tight-set guesses

[Freezing prices individually](STOPPED_PRICES.md) replaces the
logarithm of the mask count by a logarithm of the inverse separation
fraction and handles arbitrary membership counts.

**Update.** [Zeros-first refinement](ZERO_FIRST.md) proves the additive
bound and K ≤ 2s for every matroid. It orders equal-count signatures
with zeros first, reversing the previous bit convention.

**Update.** [Mask interpolation](MASK_INTERPOLATION.md) gives the additive
bound for any number of masks in fixed lexicographic priority over every
field, and a factor of two for arbitrary interleavings within a layer.

**Update.** [Transport](MASK_TRANSPORT.md) replaces the closest-pair
requirement with an allowance for a matching of exceptional pairs.

Suppose each label belongs to exactly j of k masks Aᵢ. Put labels
with identical membership bits in one cell. Let

    s = ∑ᵢ r(Aᵢ) − j r(E),
    K = max_R [r(R) + r(E − R) − r(E)]

where R ranges over unions of cells. Each basis B has the same total
slack s, the sum of r(Aᵢ) − |B ∩ Aᵢ|. All ranks are unweighted.

**Theorem.** For every matroid, if s > 0,

    K ≤ s √(2π ln min(k,2s)).

If s = 0 then K = 0. More precisely, for a particular nontrivial
cut R, write h for the minimum Hamming distance between signatures
on opposite sides. The connectivity of R is at most

    s √(4π ln min(k,2s) / h).                                (1)

Here h ≥ 2 by equal signature weights. Thus a code with separation
Ω(log k) gives a constant factor, even with unbounded cells. The
prior [harmonic bound](CUT_DECAY.md#removing-the-dependence-on-k)
remains worth using for small k. No field assumption is involved.

## What this buys in the comparison model

For arbitrary masks first form [count layers](MASK_LAYERS.md) and
contract higher layers. Write L for the loss bound for this step
and S for the rank saving. The sum of the layer budgets s is at
most S. Apply [local cut prediction](LOCAL_CUT.md) inside each
layer. This needs one ordinary minor optimisation per cell, without
any weight comparisons between cells. The rank-sized prediction
has at most

    L + S √(2π ln min(k,2S))

misses, with the second term zero when S = 0. We can use (1)
on the actual locally maximal cut in each layer or take the better
of this construction and [random priorities](MASK_REFINE.md).
The new prediction may be dependent. For two orders agreeing
within cells in a single layer, the prediction is identical when
all structural choices and padding are fixed. Their bases therefore
differ by at most 2K misses.

As usual, if the preparation and local solves take expected linear
comparisons on every minor and the expected miss bound is at most
n/24, [square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
gives exact expected linear comparisons. Finding sufficiently good
masks on arbitrary instances remains open. The Gaussian experiment
below costs the algorithm **zero comparisons**. It only bounds K.

## A comparison principle for matroid bases

For a score vector x write f(x) = max_B ∑_{e ∈ B} x_e. Let X,Y
be centred Gaussian vectors indexed by the labels. If

    E (X_e − X_b)² ≥ E (Y_e − Y_b)²       for every pair e,b,

then for any fixed vector a,

    E f(a + X) ≥ E f(a + Y).                                  (2)

This uses the geometry of greedy optimisation. Comparing the
variances of the scores of *whole bases* would require stronger
hypotheses.

**Proof.** The function f is submodular on the coordinate lattice.
Shift two input vectors by the same constant to be nonnegative,
which adds the same rank times that constant to every optimum.
Greedy expresses f as the integral of the ranks of upper level sets.
Coordinate maximum and minimum give union and intersection at
each level, so rank submodularity proves the assertion.

Smooth f by adding independent Gaussian noise of standard deviation
ε to each coordinate and taking expectation. Lattice submodularity
survives, so the smooth Hessian H has nonpositive off-diagonal
entries by mixed finite differences. Its row sums vanish because
shifting all scores by t adds exactly t r(E). These statements
also handle repeated signatures and permanent ties.

Take X,Y independent and evaluate the smoothed function at

    a + √t X + √(1−t) Y,       0 < t < 1.

For C = Cov(X) − Cov(Y), the derivative of its expectation is

    ½ E ∑_{i,j} Hᵢⱼ Cᵢⱼ
      = ¼ E ∑_{i,j} (−Hᵢⱼ)(Cᵢᵢ + Cⱼⱼ − 2Cᵢⱼ) ≥ 0.

Indeed write each vector as a linear image of independent standard
normals. Differentiation followed by integration by parts in each
normal coordinate replaces a normal times a first derivative by
the corresponding second derivatives, cancelling the square roots.
The smoothed function has bounded first and second derivatives
for fixed ε by Lipschitz continuity and Gaussian convolution.
This also justifies differentiation locally in t. Continuity at
the endpoints and then ε tending to zero give (2), again by the
Lipschitz bound. Singular covariance matrices cause no difficulty.

## Paying for a cut

Give each mask an independent standard normal price zᵢ. Let X_e
be the sum of prices of masks containing e. The increment variance
is exactly Hamming distance. In (2) take Y_e = √h g on R and zero
elsewhere, using one standard normal g. At zero offset, the expected
optimum for Y is

    √(h/(2π)) [r(R) − (r(E) − r(E − R))].

Indeed positive g asks for as many R labels as possible and negative
g asks for as few as possible. Meanwhile every basis scores

    ∑ᵢ zᵢ r(Aᵢ) − ∑ᵢ zᵢ slackᵢ(B) ≤ ∑ᵢ zᵢ r(Aᵢ) + s maxᵢ(−zᵢ).

The first sum has mean zero. For m prices the expected maximum is
at most √(2 ln m), by bounding its exponential moment by m exp(t²/2)
and minimising ln(m)/t + t/2 for t > 0. This proves (1) with k.

To use fewer prices in the upper bound, fix bases B,C attaining
the two extreme R counts. At most 2s masks have positive slack
in either. Call these active. In (2) add a deterministic bonus M
for each membership in an inactive mask on **both** sides, then
subtract M times the sum of the inactive ranks. This penalises
inactive slack. As M tends to infinity only bases filling every
inactive mask remain. B,C both survive, so the lower bound is
unchanged. Passage under expectation follows by bounding between
the random score of B and the unrestricted optimum. Inactive
prices now contribute a common mean-zero term. Apply the maximum
bound just to active prices. If none remain, both sides force
zero connectivity. This proves the claimed truncation.

## Unequal masks and unequal slacks

There is also a bound without equal signature weights. Take **any**
two bases B,C and let pᵢ be their average slack on Aᵢ. Let
λᵢ = r(Aᵢ) + r(E − Aᵢ) − r(E), the largest possible slack.
Assign nonnegative scales σᵢ to the masks. For any cut R let h be
the minimum across the cut of the sum of σᵢ² on differing bits.
With φ and Φ the standard normal density and distribution function,

    √(h/(2π)) · ||B ∩ R| − |C ∩ R||
        ≤ ∑ᵢ σᵢ λᵢ φ(Φ⁻¹(pᵢ/λᵢ)).                            (3)

Take an endpoint or zero-width term as zero. To bound the total
absolute change in cell counts divided by two, let R collect cells
whose counts increased. Unlike a bound on the number of changed
cells, this charges the magnitude of the changes.

For the proof give mask i price aᵢ + σᵢ zᵢ. In (2) keep the
deterministic part on both sides. On the right choose between
B,C according to the sign of g, taking the larger R count for
positive g. Subtract the average deterministic score of B,C.
The left side of (3) is the resulting lower bound. On the mask
side, each slack is between zero and λᵢ, giving the upper bound

    ∑ᵢ [aᵢ pᵢ + λᵢ E max(0, −aᵢ − σᵢ zᵢ)].

Minimise each term at aᵢ = −σᵢ Φ⁻¹(pᵢ/λᵢ), taking limits at
endpoints. Integrating z φ(z) gives (3). This permits wide masks
filled by both witnesses to separate labels for free.

## Verification scope

[GaussianCut.lean](../../LinearMatroid/GaussianCut.lean) proves the
integer threshold lattice inequality and the finite trace sign
argument over rationals, including centring and transposition.
The real analysis, probabilistic comparison and applications here
remain mathematical proofs. [The checker](../../scripts/check_gaussian_cut.py)
tests the bounds directly by enumeration on small instances.
