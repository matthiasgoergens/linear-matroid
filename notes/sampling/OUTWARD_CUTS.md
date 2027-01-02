# Separate the prediction and the certified pool

[A global price grid](BUCKET_PATCH.md) removes the hidden boundary qualification below and allows arbitrary pools.

The [matched sampling theorem](MATCHED_RATES.md) used one set of half
the labels for two jobs. We can separate them. This permits a pool
of *any* positive constant fraction, chosen with hindsight by unknown
cutoffs. Its rejection rule must be sound given the comparisons.
The prediction may use entirely different groups and need certify
nothing. The distinction matters even on
[parallel pairs](../adaptive-tests/BUCKET_RETENTION.md).

## A sufficient condition for general linear comparisons

Work on any two disjoint bases of size r with strict cheap-first
prices. Suppose we have two preparations each costing expected O(r)
comparisons. Each produces a partition into boundedly many groups.
All expectations are on every fixed input. A cut mask takes an
arbitrary price prefix in each group, including empty and full.

1. **Prediction.** The expected minimum Hamming distance of a cut
   mask to the optimum is at most 0.273 · 2r.
2. **Certification.** In hindsight choose a cut mask Y, put X = E−Y
   and choose any matroid Q on X. For every order consistent with
   the second preparation's comparisons, every global winner in X
   must win in Q. Hold the chosen labelled X and Q fixed in this
   test. For some constant c > 0 require

       E|X| ≥ c r,       E rank(Q) ≤ 0.2731 E|X|.

Then arbitrary matroids admit exact Las Vegas optimisation in expected
linear comparisons. The hypotheses are open. We do not require that
the cutoffs be known, that Q be a minor, or that the same draws be
good at both jobs. The test in item 2 is stronger than being correct on the actual
order alone.

## Prediction at a fixed additive tolerance

For any fixed ε > 0 round the prefix sizes to a grid with spacing
at most εr/g per group, or use every position if that is below one.
Find all grid prefixes by linear selection at each grid point. There
are O(g/ε+1) grid points in each group and a constant number of
resulting masks for fixed g and ε. One differs from the best mask
on at most εr positions. Apply [shared checks](../prediction/SHARED_CHECKS.md)
at additive tolerance ε/4 and failure probability ε/4. The expected
error fraction is at most 0.273+ε. This avoids the multiplicative
loss of [three probes](../prediction/GROUP_CUTS.md) when fixed additive
error is acceptable. Conversely that algorithm needs no target
tolerance and is exact at zero error.

[Shared padding](../structure/SHARED_PADDING.md) gives accuracy
0.727 minus arbitrarily little on every restriction of every matroid.
This is exactly the prediction hypothesis of section 1 of matched
sampling. It supplies no certified pool by itself.

## Round the predicted winner side outwards

Use the second preparation and a fresh grid of spacing at most
c r/(10000g), again using every position for small groups. Round
each hidden prefix **up**. The remaining pool A is contained in X
and loses at most c r/10000 labels. The restriction Q|A is still
sound. Every global winner in A won in Q, and deleting competitors
preserves its win. Rank cannot rise. This is why we do not round
back to a prescribed cardinality.

No hidden choices need be computed. Enumerate all grid masks and
all matroids R on the corresponding A. Test soundness on every
extension of the current transcript. Maximise the public score

    1.87 (0.273 |A| − rank(R)) + |A|/4000.

The empty pool gives zero. Structural work is free. The rounded
witness is available for every outcome. Writing x = E|X| we have
E|A| ≥ 0.9999 x and E rank(Q|A) ≤ 0.2731 x for that witness.
Thus the expected maximum score is at least

    [1.87 (0.273 · 0.9999 − 0.2731) + 0.9999/4000] x ≥ x/100000.

Apply matched sampling to the maximiser. In expectation the number
of certified losers exceeds the size of the purchased sample by
at least c r/100000. Every rejection lifts by soundness. Use the
reversed dual of the [two-base reduction](../projections/PARTIAL_STEP.md)
on the current n-label problem. Its r is at least n/4 and padding
cannot be counted among these decisions. Recurse on the sample
and the residual. The expected total child size is at most
(1−c/400000)n, giving summable work and almost sure termination.
As in matched sampling the comparison tree can require exponential
or greater structural computation.

**Qualification on hidden comparisons.** It is enough for the
witness to remain sound on A given just the rounded grid comparisons.
It is *not* enough in this proof to condition on the precise unknown
boundary inside a grid cell. One may allow comparisons separating
Y and X when the cutoffs already lie on the grid, or when their
effect on the restricted rule is implied by the grid transcript.
For arbitrary cutoffs use the unconditional transcript test in item 2.

## One witness for both jobs

If the second preparation has x ≥ r and E rank(Q) ≤ 0.273 x,
the first hypothesis follows automatically. Predict Y in hindsight.
At most rank(Q) winners are missed. Since |Y| = 2r−|X| the number
of false positives equals the misses plus r−|X|. Thus the expected
total error is at most r−0.454 x ≤ 0.546 r. This includes variable
pool sizes either side of r on individual outcomes.

For a concrete certificate take any I ⊆ Y that wins throughout the
restriction to X ∪ I on all compatible orders. Use R = (M/I)|X
of rank at most r−|I|. With x = 1.2 r in expectation, for example,
it suffices to retain 0.6724 r labels in expectation. The smaller
absolute retention target uses a smaller proposed winner side.

[Lean](../../LinearMatroid/GroupCuts.lean) checks the restriction
implication for individual marginal tests, the rounded score inequality
and the Hamming count. The grid search and reduction are written proofs.
