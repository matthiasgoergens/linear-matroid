# One question just before each contraction

[Comparing price regions](PRICE_REGIONS.md) reduces the dependence on
the number of quota runs from linear to square root.

[A shared quota forecast](QUOTA_FORECAST.md) needs one comparison per
contraction after sampling and allows crossing constraints.

[The price of abstention](CONTRACTION_COST.md) separates unmarked
errors from certified answers even on uniform matroids.

Fix the matroid and its strict price order. Shuffle the labels uniformly,
independently of prices. Just before contracting x, ask

> Would x belong to the cheapest basis of the current minor?

Contract x regardless of the answer. The entire shuffle is available
up front. Return one bit per label at the end. No intermediate basis
or exchange partner is requested.

**Equivalence.** The following are equivalent in expected weight comparisons
on every fixed input, with all unweighted work free.

1. Exact optimisation on arbitrary matroids in O(n).
2. For every fixed ε > 0, predict the [slot tests](SLOT_TRANSFER.md)
   with full intervals, unsorted anchors C and an independent uniform
   priority on outsiders U, in Oε(|C| + |U|), with at most ε|U|
   expected wrong bits.
3. Predict the contraction bits above to expected Hamming error at most
   n/1024 in O(n), just on matroids presented as two disjoint bases.

The expectation in 2 and 3 includes the shuffle. The predictor must
answer for the supplied shuffle. It cannot pick a convenient order.
For 2, requiring this error bound for each individual permutation
instead would run into the [fixed priority lower bound](SLOT_PRIORITY.md).

## From optimisation to slot tests

For x in U, let L be the anchors cheaper than x. Its bit is the rank
increment of x over L together with the outsiders preceding x in the
shuffle. Each x uses its own L.

Cut the shuffle into b consecutive bands, where b = ceil(1/ε).
For the band sizes draw |U| independent uniform integers in [0,b)
and use the counts, including zeros. This has exactly the joint law
of assigning independent bands to labels and shuffling within each
band. Indeed conditional on the counts, each assignment of those
sizes is equally likely and the internal orders are uniform.

For each band contract all earlier bands, delete all later ones and
solve on **the anchors plus this band** in true price order. Report
membership in that optimum for the band's outsiders. This costs
O(b|C| + |U|) in expectation by 1.

Fix x and condition on all other band assignments. Let Fᵢ consist of
L and all other outsiders in bands strictly before i. If x lands in i,
both tests use contexts between Fᵢ and Fᵢ₊₁. The desired test includes
earlier bandmates in shuffle order, while the computed test includes
cheaper bandmates. As i increases the marginal of x over Fᵢ can
drop only once. Thus at most one of the b choices permits an error,
whatever the internal orders. Each x has error probability at most 1/b.

### We can even identify the uncertain labels

To get the optimistic endpoint for a whole band, contract earlier
bands and solve on C alone. Use the [batched circuit filter](../../THEORY.md#verification-and-sampling)
for the band's outsiders against this optimum. This tests precisely
the marginal over Fᵢ since the greedy winners cheaper than x span
the cheaper anchors in that contraction.

Run this again in the dual with prices and bands reversed. Now the
context consists of dearer anchors and strictly later bands, exactly
the complement of Fᵢ₊₁ ∪ {x}. By the dual rank formula this marginal
is one minus the primal marginal over Fᵢ₊₁. Complement the answer.
The two endpoints enclose the requested bit, so report it if they
agree and abstain otherwise. The same one-drop argument bounds the
expected number of abstentions by |U|/b. Batched filtering costs
expected O(|C| + band size) comparisons per direction per band.

## From slots to contractions

Use the original labels as anchors. Give each a parallel outsider copy
priced immediately before the original, breaking ties by identity.
An original loop gets a loop copy. Comparisons cost at most one
original comparison. Give the copies the supplied shuffle.

The cheaper anchors for the copy of x are exactly the originals
cheaper than x. Earlier copies have the same effect on rank as their
originals. Hence its slot test is precisely the contraction question.
Here full intervals specify the tests, even if a simulator knows extra
comparisons. The two-base promise concerns the original matroid.

## Why the answers buy progress

Write G for the initial minimum basis and H for the yes labels.
**H is a subset of G.** Contracting a prefix R adds R to the cheaper
context in the greedy test. A positive marginal there stays positive
when R is removed.

How many survive? Conditional on the first i labels, the next label
is uniform among the n−i remaining. Exactly r−rank(R) of those would
answer yes, where r is the initial rank. For n positive,

    E|H| = ∑_{i=0}^{n−1} (r − E rank(Rᵢ))/(n−i)
         ≥ ∑_{i=0}^{r−1} (r−i)/n = r(r+1)/(2n).

In particular this is at least n/8 at half rank. The conditioning
is on the shuffle prefix alone, never on the predictor's output.

Let W be the predicted yes set and e its Hamming error against H.
Missing a yes costs one unit and adding a false positive costs at
most 95 units in the [noisy partial answer theorem](../certificates/NOISY.md). Thus

    E[|W| − 96 |W minus G|] ≥ E[|H| − 96e] ≥ n/32.

This is enough for exact Las Vegas optimisation by that theorem.
It does not require recognising which guesses were right.

## What remains open

The forward construction calls the very solver we seek. On parallel
copies, even its first nonempty band contains all the originals as
anchors, so recursing on it gives no size reduction. The useful
target is a direct predictor for 3. In particular one can ignore
the exact sequence of evictions and even the identities of the
winners that vanish before their turn.

[Lean](../../LinearMatroid/RandomSlots.lean) checks soundness, the count of
possible next winners, the summed rank lower bound, the one-drop
error bound and the integer score calculation. The shuffle laws,
expectations, parallel extension and algorithmic reductions are
written arguments.
