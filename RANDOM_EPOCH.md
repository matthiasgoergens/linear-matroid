# Expose mask bits in a random order

Let A be the cheaper half in a prior on strict orders of m labels,
G the minimum basis, θ=H(A)/m>0 and B=log₂(2/θ). Put

    g = E ‖E[1_G | A] − E 1_G‖².

**Lemma.** If g ≤ c m θ²/B for a small enough absolute c,
O(m + Bu/θ) comparisons suffice to split exactly at A or predict u>0
memberships. With u=0 on splits, E u = Ω(m θ/B). Conditional
on the state choosing prediction, the expected errors including
displacement of the exact residual answer are at most δu, δ=1/64.

The point of the random order is to find many bits whose uncertainty
survives revealing other bits of comparable difficulty.

## Account for entropy once

Take an independent random permutation of the labels. Write hᵢ for
the entropy of bit i given the permutation and earlier bits, averaged
over histories. These numbers decrease weakly. Dropping the last
conditioning bit can only increase entropy and swapping two successive
positions preserves the permutation law. Their sum is T=mθ.

Use the first position as one epoch with j=0. Then for j=1,2,4,...
below m take the next min(j,m−j) positions after the first j.
A state consists of the permutation and first j bits. In a fixed
state let pᵢ be the minority probability of an epoch bit. Let eᵢ
and Hᵢ be its mean Bayes error and conditional entropy given the
earlier bits of this epoch. Thus Hᵢ≤H₂(eᵢ) by concavity, with H₂
binary entropy. Summing over epochs and averaging over states gives

    ∑ E ∑ Hᵢ = T,       ∑ E ∑ H₂(pᵢ) ≤ 3T.

Indeed the second cost per epoch is its length times h_{j+1}.
For j≥2 charge twice the preceding j/2 positions. The first two
singletons together cost at most T.

Discard the following terms. Each discard costs at most T/8 in
the first sum, choosing constants in order.

* Bits with eᵢ<κpᵢ. Uniformly for 0<p≤1/2 the ratio H₂(κp)/H₂(p)
  tends to zero with κ, using H₂(x) between x log₂(1/x) and
  x log₂(e/x).
* Epochs with j+1<T/32. Their total length is at most T/16.
  Index remaining epochs by l=max(0,⌈log₂((j+1)/T)⌉). Each l
  occurs O(1) times, l=O(B), and length is at most 2^l T.
* Bits with pᵢ<2^(−C−2l). Their total cost is bounded by a constant
  times T ∑_{l≥0} (C+2l+2) 2^(−C−l). Take C sufficiently large.
* In each state group survivors by minority outcome and dyadic
  band λ≤pᵢ<2λ. Drop groups with size N<α T/(l+1)³. There are
  O(l+1) groups per state, so this costs O(α T) for α small.

Every remaining group satisfies log(2m/N)=O(B).

## Pay for large slack

In a state let c' and p' denote conditional mask and winner
marginals, s=E[rank(A) | state]−c'·p'. The greedy identity
rank(A)=|A ∩ G| makes s a sum of conditional covariances.
For each epoch,

    E s ≤ √(m min(1,T/(j+1)) g) ≤ O(2^(−l/2) √(m g)).

Indeed one may replace the winner vector by its conditional mean
given A and the permutation. Its expected residual variance is at
most g by total variance. For A, exposed bits have zero variance,
and each remaining position has mean variance bounded by its mean
entropy h_{j+1}≤T/(j+1). Apply Cauchy–Schwarz.

Within a group amplify the minority event by the [independent-copy
argument](MASK_UNION.md#1-amplification-even-when-uncertainty-is-concentrated-on-rare-histories).
Use the union of masks for rare ones or intersection for rare zeros.
Earlier amplified group bits disclose at most all earlier epoch bits
in all copies. Taking β=κλ gives Bayes errors at least κ/64 in the
new list. By submodularity of rank minus any fixed basis count,
and its nonnegativity, the new slack against independent winners
is at most s/λ.

The [two-radius prediction lemma](TWO_RADII.md) thus applies whenever

    s ≤ c₁ λ N/√B

for a sufficiently small fixed c₁. Discard failing groups. Each
costs at most O((l+1)λN) entropy, hence O((l+1) √B s).
Summed over groups and epochs the expected loss is at most

    O(√(B m g)) ∑_{l≥0} (l+1)² 2^(−l/2) ≤ T/8

by choosing c small. This is the fifth discard.

## Implement one epoch

Some fixed epoch therefore carries Ω(T/B) surviving entropy in
expectation. Within each state take a surviving group of largest
size. Its size dominates a constant times the state's surviving
entropy because the sum of the bounds O(λ log₂(2/λ)) over all
dyadic bands and both outcomes is finite. A permutation can also
be fixed by averaging before seeing any actual keys.

Find A by linear selection, retaining only the state for prediction.
If no group remains or the largest has N<ε T/B, use A to split
exactly. For sufficiently small constant ε this loses at most half
the expected surviving entropy at this epoch by the preceding
size bound. Otherwise use the two-radius lemma. Thus E u=Ω(T/B).
In the expensive case u=Ω(DN)=Ω(Dmθ/B), so the O(mD) sorting
cost is O(Bu/θ). The cheap case costs O(m).
The error guarantee uses the state prior, ignoring the extra
selection outcomes. Each wrong fixing can displace at most one
residual bit. This gives the claimed error and size guarantees.
