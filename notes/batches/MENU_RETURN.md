# Find the best forecast in each of many menus

For each target we may have several unrelated ways to solve it.
We can afford to correct the best forecast in each menu. Some of
the others could require sorting if we corrected them all. Can we
find the best forecasts too?

**Yes for bounded menus, at the same asymptotic comparison cost
as knowing the best error budgets up to rounding.** The algorithm
can discard the best proposal on a sample. One last capped batch
recovers every minimiser, including discarded ones.

## Exact result

There are n ≥ 1 keys with one unknown strict order. Ties are broken
publicly. Supply any list of menus. Each has between one and s options.
An option is a bundle of at most b ordinary basis correction requests,
with b ≥ 1. Each request specifies a matroid on a subset of the keys
and a reference basis. It may use either direction of the order.
Its error is the number of greedy winners outside the reference.
The cost k of an option is the sum of its errors.

Return **every minimum-cost option in every menu**, with its true cost
and all its exact greedy bases. Write

    Q = Σ over menus (1 + (minimum k)²).

The expected comparison bound on each fixed order is

    O(n [log₂(2+Q/n) + log₂(2+sb)]).

Structural computations may be exponential. Neither Q nor the
minimising choices are supplied. For s and b constant this matches
the [capped batch](CAPPED_BATCH.md) bound with the individual minimum
costs supplied as caps. It covers choosing forecasts independently
in a batch of matroids, and the matroid itself can change with the option.

**Why charge one per menu?** Give each pair of keys a separate menu
containing the two proposed singleton bases of the rank-one uniform
matroid on that pair. Every minimum error is zero, and returning
the minimisers sorts. Groups of size d on disjoint keys give the
same obstruction at order n log d with Θ(nd) menus.

## Application to a single arbitrary matroid

Take a public binary partition tree with singleton leaves. Each node
U offers at most s pairs of references as in
[flexible blocks](../cuts/FLEXIBLE_BLOCK.md#both-directions). Require
the two internal reference sizes to sum to at least |U|. Use the
two external winner lists as one option. Its total error is exactly
the sum of the list lengths. Let kᵤ be the smallest such sum, with
the choice allowed to depend on the full hidden order.

The algorithm gives both exact lists for a best pair at every node.
Process the nodes bottom up. At most kᵤ labels remain undecided at U
after its two passes, and none remain at the root. At an internal
node the two local solves use at most the two child bounds plus
the current load per solve. Include one unit for each leaf. Sorting
these local problems and using t log(2+t) = O(1+t²) gives

    O(n log₂(2+s) + Σᵤ kᵤ²)

expected comparisons. In particular for bounded menus the tree
need not be balanced and linear total squared minimum load suffices.
We need no bounds on the other loads or on any future minor.
[Screening whole trees](../cuts/MENU_SCREEN.md) has different advantages
for large menus and when the tree itself is hidden.

## A ratio that survives thinning

Draw one fair bit per key. In each request contract absent reference
members and delete absent outsiders. The remaining reference is a
basis of this minor. Repeating the operation agrees with thinning
directly to the nested sample.

If a request has k misses its sampled count z is at most k and
dominates Z distributed as Binomial(k,1/4). As in
[two-sided thinning](../sampling/SHARED_SAMPLE.md#two-independent-thinnings),
contract absent reference members first. Each retained losing member
still loses, forcing at least that many winning outsiders. Mark that
many before looking at outsider coins. Marked outsiders that survive
deletion still win. Thinning the k original losses twice gives Z.
The construction is marginal for each request, with no independence
required across requests.

For w(k) = 1+k² we have

    E[w(k)/w(z)] ≤ 64.

Indeed w(k) ≤ (k+1)(k+2) ≤ 4w(k), and

    (k+1)(k+2) E[1/((Z+1)(Z+2))] ≤ 16.

For the last inequality multiply the binomial probabilities at i
by (k+1)(k+2)/((i+1)(i+2)). This gives 16 times the probabilities
at i+2 for k+2 trials. Sum over i.

For a bundle choose the largest individual error before the thinning.
The full score w(total error) is at most b² times its score, and the
sampled bundle score is at least its sampled score. Consequently the
maximum R of the parent-to-child score ratios over **all** options in
one menu has conditional expectation at most C = 64sb², by summing.
This is conditional only on the sample at the parent, before drawing
the next sample.

## Keeping alternatives

Use nested common half-samples down to the empty set, with the full
input at depth zero. Set Aⱼ = (2C)^(j+1). At the empty sample retain
all options with score one. On return to depth j do the following.

1. For every option retained by the child, recompute its exact answer
   and score on the keys at this level. Use one ordinary
   [batch correction](BATCH_CORRECTION.md) per polarity, with fresh
   coins. No individual correction is run on its own.
2. In each menu let Mⱼ be the smallest score just computed. Keep every
   computed option with score at most Aⱼ Mⱼ.

All menus retain at least one option. The comparisons used internally
by the batches do not influence retention. An empty sample is reached
almost surely. For analysis we may continue empty samples forever.

## The price of discarding the best

Fix one menu and a benchmark option minimising its original score W.
At depth j write Dⱼ for Mⱼ if the benchmark is absent after pruning,
zero otherwise. Let Rⱼ be the ratio maximum for the thinning to j+1.
Pointwise,

    Dⱼ ≤ W/Aⱼ + Rⱼ Dⱼ₊₁.

A fresh discard requires Aⱼ Mⱼ below the benchmark's current score,
which is at most W. For an inherited discard take the option attaining
the child minimum. We tested it again and its score grew by at most
Rⱼ. This comparison uses no independence between the child minimum
and the thinning.

Consequently, conditional on the current sample,

    E Dⱼ ≤ 2W/Aⱼ,             E Mⱼ ≤ (1+2/Aⱼ) W.

For finite depth, start by solving every option at the last sample.
Condition first on the next sample. The inductive bound on Dⱼ₊₁
is uniform there, and Rⱼ is already determined. Thus the second
term costs at most 2CW/Aⱼ₊₁ = W/Aⱼ. The second inequality follows
since a retained benchmark bounds the minimum. Let the truncation
depth grow. For a fixed instance all scores are bounded and these
values stabilise almost surely once the empty sample is reached.

## Recomputing and restoring

At depth j each menu sends at most s options to the correction
batch, each of score at most Rⱼ Aⱼ₊₁ Mⱼ₊₁ on the current keys.
The sum of squared request errors in an option is at most its score.
Conditioning as above, the expected total squared bill is at most

    s C (Aⱼ₊₁+2) Q.

The expected key count is n/2^j. By joint concavity and monotonicity
of u log₂(2+v/u), the expected comparison cost at depth j is at most

    O((n/2^j) [log₂(2+Q/n) + (j+1) log₂(2+sb)]).

This sums to the claimed order.

Finally M₀ = 1+t² supplies a valid upper bound t on the minimum total
error in that menu. Give **every** original request of that menu cap t,
including requests in discarded options. A single capped batch per
polarity costs the stated order since the expected sum of squared
caps plus rounding is at most 2sb Σ E M₀ = O(sbQ), using (1+t)² ≤ 2M₀.
Any option with an overflow is strictly worse than the incumbent.
Compare the remaining exact totals by free work. This last step is
why the returned minimisers are exact on every completed run.

## Checks and scope

[MenuReturn.lean](../../LinearMatroid/MenuReturn.lean) proves the inverse
binomial moment by two size-bias identities, the discard and expectation
arithmetic and a cutoff lemma. [SharedSample.lean](../../LinearMatroid/SharedSample.lean)
handles the two matroid monotonicity steps. The recursive assembly and
asymptotic bounds are written proofs.

[Finite checks](../../scripts/check_choice_correction.py) use direct
greedy scans on binary examples and deliberately small retention
ratios to exercise errors. With five parallel pairs the sampled scores
can be 5 and 1 while the full scores are 5 and 10. Dropping the first
at ratio four loses the better forecast. The capped call recovers it.

We do not have a construction of low-cost menus for arbitrary matroids.
