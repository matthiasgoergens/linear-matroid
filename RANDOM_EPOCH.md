# Expose mask bits in a random order

Let A be the cheaper half in a prior on strict orders of m labels,
G the minimum basis, θ=H(A)/m>0 and B=log₂(2/θ). Put

    g = E ‖E[1_G | A] − E 1_G‖².

**Lemma.** If g ≤ c m θ² for a small enough absolute c,
O(m + Bu) comparisons suffice to split exactly at A or predict u>0
memberships. With u=0 on splits, E u = Ω(m θ). The expected errors including
displacement of the exact residual answer are at most δ E u, δ=1/64.

The point of the random order is to find many bits whose uncertainty
survives revealing other bits of comparable difficulty.

## Account for entropy once

Find A once by linear selection. We expose its bits in an
independent random permutation, using only revealed information.
Use the first position as one epoch with j=0. Then for j=1,2,4,...
below m take the next min(j,m−j) positions after the first j.
Before exposing the epoch bits we may choose labels for prediction
using the previous history and identities in this epoch. After
exposing the epoch bits also reveal the A bits of all newly
predicted labels. Ignore actual comparison outcomes in all these
choices. In particular future permutation positions remain uniform
among remaining labels, including those with extra reveals.

Let hᵢ be the mean entropy of the bit at position i given earlier
positions, previous extra reveals and the permutation. These numbers
decrease weakly. Drop the conditioning on position i's bit and
any extra reveals made just after it when bounding h_{i+1}. The
history before i does not distinguish i from i+1 since earlier
extra reveals used only then completed epochs. Swapping the two
positions preserves the law. By the chain rule

    T−E u ≤ ∑ hᵢ ≤ T,      T=mθ,

where u is total predicted labels. Each extra reveal costs at most
one bit and the permutation itself is independent of A.

A state includes the past reveals and permutation through the
current epoch (future identities in order are unnecessary). In a fixed
state let pᵢ be the minority probability of an epoch bit. Let eᵢ
and Hᵢ be its mean Bayes error and conditional entropy given the
earlier bits of this epoch. Thus Hᵢ≤H₂(eᵢ) by concavity, with H₂
binary entropy. Summing over epochs and averaging over states gives

    ∑ E ∑ Hᵢ ≥ T−E u,       ∑ E ∑ H₂(pᵢ) ≤ 3T.

Indeed the second cost per epoch is its length times h_{j+1}.
For j≥2 charge twice the preceding j/2 positions. The first two
singletons together cost at most T.

Discard the following terms. Each discard costs at most T/8 in
entropy, choosing constants in order.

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

The [growing-ball lemma](GROWING_BALLS.md) thus applies whenever

    s ≤ c₁ λ N

for a sufficiently small fixed c₁. Discard failing groups. Each
costs at most O((l+1)λN) entropy, hence O((l+1) s).
Summed over groups and epochs the expected loss is at most

    O(√(m g)) ∑_{l≥0} (l+1)² 2^(−l/2) ≤ T/8

by choosing c small. This is the fifth discard.

## Use every epoch

In each state take a largest surviving group, skipping empty states.
Its size dominates a constant times the state's surviving entropy
because the sum of the bounds O(λ log₂(2/λ)) over all dyadic bands
and both outcomes is finite. Apply the growing-ball lemma to this
group. It predicts P≥N/2 labels in O(P B) comparisons. Previously
predicted labels have deterministic bits in the state, also after
amplification, so none is selected again. This specifies the extra
reveals used above without depending on future positions.

Thus E u ≥ Ω(max(0,3T/8−E u)), implying E u=Ω(T). The total sorting
cost is O(Bu). Conditional on each pre-epoch state the expected
errors of its predictions are ≤δP/2. Summing expectations gives
≤δ E u/2 even though later states can depend on earlier mask bits.
One can defer all local sorts until after choosing every block.

If u=0 use A to split exactly. Otherwise fix all predictions. By
[one-fixing](SCORE_WINDOWS.md#a-sharper-consequence-for-arbitrary-matroids)
the exact residual answer incurs at most one further error per
wrong bit. The error guarantee is in expectation over states.
