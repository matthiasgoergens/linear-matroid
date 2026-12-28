# Forecast only the digits still needed for each dual price

Use the word setup of [dual price differences](PRICE_DIFFERENCES.md).
The same code also works for completely arbitrary binary words.
It does not require that a word be an address in the actual weight
order. In particular one label's word can be a strict prefix of
another's. We pay for the terminal lengths.

Take n words of lengths j(x) ≤ L, with L ≤ n. A header of A bits
under a fixed public prefix code gives the lengths and, for every
d = 1,…,L, a matroid N_d on the labels active there, j(x) ≥ d.
For example send one basis G of the original matroid. For each d
contract the inactive members of G and delete the other inactive
labels. Or use any other rule known from the header. The label
lengths can always be sent by histogram and multinomial index
in O(n) plus n times the entropy of their empirical distribution.

Bucket the active labels by their first d bits in increasing binary
order. In N_d contract earlier buckets and restrict to each bucket I.
Using one sampling rate p_x per label in [δ,1−δ], let

    K_d = Σ_I −log₂ E 2^(−distance(sample in I, bases of I)).

Here δ is a fixed positive dyadic constant below 1/2 and the bits
are independent. There is a public subprobability on word vectors
with negative log mass at most

    O_δ(n + A + Σ_d K_d).

For price words include in the header the rule recovering the gap
indices and the used gaps. Then the same bound gives the log size
of a menu at a prescribed budget and the
[price search consequence](PRICE_DIFFERENCES.md) follows. The masks
and matroids are for coding only. They need no agreement with the
basis being optimised.

## One mask for each depth that is used

Round the rates once by [hidden rates](../pivots/BIASED_VOLUME.md#rounding-arbitrarily-many-real-parameters).
The same n bits work across all depths by linearity of expectation.
Below use the rounded K_d. Put λ = log₂(1/(1−δ/2)). In the header
also send in unary

    cap_d = ceil(4(K_d+1)/λ).

The total extra length fits the bound. All choices below can be
enumerated with finite dyadic probabilities. The decoder takes
caps from the message, without evaluating any logarithms.

Start with T containing all labels. Build the reveal order backwards
by processing d from L down through 1. Draw a fresh product mask
on the d-active labels. While T contains more than cap_d active
labels, remove a uniformly random active member x from T, recording
x and d. Use the same mask throughout this phase. Finally remove
all remaining labels at depth zero in public order.

Decode in reverse removal order. In a record at d > 0 forecast x's
d-bit prefix using the already decoded d-active labels and the mask
on the d-active labels outside the pre-removal T. These latter
labels are still in the decoder's future. Use the first bucket
where the masked future and the decoded active labels through this
bucket span x in N_d, clamping to the last bucket. Supply the
remaining j(x)−d digits by fair coins. At zero supply the full word.

## Why it works

Fix target words. In the backwards analysis at depth d, expose
the mask outside the initial T on the active population. Let Z
be the mean of the exponential weight over the remaining bits,
using the sum of bucket distances in the exponent. With probability
at least 2^(−K_d−1) we have Z ≥ 2^(−K_d−1). This follows from the
mean 2^(−K_d) and Z ≤ 1. The same bound holds conditional on all
previous phases, since the new mask is independent.

By the [simultaneous forecast bound](../pivots/VOLUME_FORECAST.md#why-the-forecast-works-with-a-reused-sample)
and its [unequal-rate version](../pivots/BIASED_VOLUME.md#comparison-compilation),
at most (K_d+1)/λ of the eligible labels have a wrong prefix forecast.
The error test uses the true prefixes on the other remaining active
labels. It does not expose any remaining mask bit. Thus the next
uniform choice is correct with probability at least 3/4. Exposing
its bit keeps Z from decreasing with probability at least δ. Repeat.
The total negative log cost of success is O_δ(n + Σ_d K_d).

At the end of phase k at most cap_k remaining labels need k bits.
Only those labels can pay a literal bit at k, since everyone removed
earlier gets at least k bits from the forecast. So the total suffix
length is at most Σ_k cap_k. In forward decoding, successful earlier
steps supply precisely the target prefixes used in the backwards
tests. This proves the mass claim. No monotonicity of K_d is used.

[PriceVolume.lean](../../LinearMatroid/PriceVolume.lean) proves the suffix
accounting from the end-of-phase caps, extending the earlier
[pruned schedule](../../LinearMatroid/PrunedForecast.lean). The probability
argument and menu reduction remain written proofs.
