# When provisional exchanges force sorting

The [pivot plan](PIVOT_PLAN.md) criterion needs a choice of reference
basis. Can we simply take either supplied basis and spend our comparisons
on choosing good pivots? **Even on a uniform matroid this can cost as much
as sorting.** The obstruction survives choosing the reference randomly,
adapting every pivot, stopping early, and ignoring a small cover of errors.

Take q/r disjoint uniform blocks of rank r on 2r labels each, r ≥ 2.
A single block suffices. Use a uniformly random strict weight order.
An algorithm chooses any reference basis B after D₀ comparisons, then
outputs a plan after D comparisons in total. All costs may be random.
Write kᵢ for the number of rows of B outside the cheapest r in block i,
lᵢ for the number of pivots there, L for their total and c for the
minimum vertex cover size of failed tests. All logs below are base two.

**Tradeoff.** Even if the reference is chosen using the entire transcript,

    2 log r · (E ∑ᵢ min(kᵢ,lᵢ) − E c) ≤ E D + (1 + 2 log e) q.

In particular a full plan built in linear comparisons has E ∑ kᵢ ≤
E c + O(q/log r). Its reference already predicts the winners at least
this accurately. For partial plans the minimum is important. The
algorithm can concentrate on blocks where it has a good reference.

**Consequence for early commitment.** If E D₀ = o(q) and r grows,
then E[L − 288c] ≥ δq for constant δ > 0 requires

    E D ≥ (δ − o(1)) q log r.

This is a lower bound for the sufficient condition in the plan theorem.
There is no such obstacle to selecting the cheapest half of each block
directly. Indeed that linear preparation gives a perfect reference, after
which any pairing passes separation. The order of these operations matters.

## Two sorted lists hidden in a plan

All pivots are internal to blocks. In each block, pad the pivot list
arbitrarily to pair all rows with all outsiders. Delete every pair
touched by a minimum cover, including in the padding. This discards
at most cᵢ pairs where cᵢ is the number of cover vertices in the block.
All remaining planned tests pass on the surviving pairs, since dropping
both endpoints only removes requirements. Every row can exchange with
every outsider in the current block, which stays balanced uniform.

Suppress block subscripts and put m = max(0, min(k,l) − cᵢ). At least
m planned pairs survive. At least m rows above the median cut and m
outsiders below it also survive, counting the padding. At each of the
first m−1 surviving pivots, even **after** removing that pivot, at least
one such row and one such outsider remain. Hence separation fails its
tail rectangle Y < Z. Reciprocity forces the current row to be dearer
than every later surviving row and the outsider cheaper than every
later surviving outsider. Thus the first m surviving pairs specify
**two sorted lists**, in opposite directions. The last of these pairs
need pass no test at all.

[PivotCost.lean](LinearMatroid/PivotCost.lean) proves this implication
from covered tests on a padded list, using only the rectangle part of
separation. [The exhaustive check](check_pivot_cost.py) runs through
every order and subset of erased pairs up to rank four. Relabelling
lets us use the same padded pairing throughout.

## Charging comparisons even at a random stopping time

Fix the private coins and a leaf at depth d. Its plan and reference
are fixed. Any subset of its pivot positions specifies two lists per
block. For a particular subset of sizes sᵢ, the unconditional probability
that all those lists are sorted as required is

    ∏ᵢ 1/(sᵢ!)² ≤ exp(2q) r^(−2∑ᵢ sᵢ),

since r^s/s! ≤ exp(r). The lists use disjoint labels. We have made
no independence assumption conditional on reaching the leaf.

Let M be the sum of the mᵢ above. Every order reaching this leaf has
a witnessing subset of size M, possibly different for every order.
Bound the contribution to E[r^(2M) 2^(−D)] by summing over all at
most 2^q subsets, using the displayed probability times r^(2∑ᵢ sᵢ)
and the leaf factor 2^(−d). The leaf factors sum to at most one by
prefix freeness. Averaging back over coins gives

    E[r^(2M) 2^(−D)] ≤ 2^q exp(2q).

Taking logs by Jensen and using M ≥ ∑ᵢ min(kᵢ,lᵢ) − c proves the
tradeoff. This argument and the next are written proofs.

## How much can early comparisons help?

Condition on the coins, the transcript through commitment, and even
the exact ranks of all touched labels. Within each block the untouched
labels are exchangeable. If t labels were touched in a block, of which
a are rows, the number of expensive untouched rows is hypergeometric
with sample size r−a and standard deviation at most √r/2 (the draws
have nonpositive covariance). Its mean differs from (r−a)/2 by at most
t/2, since the remaining population has imbalance at most t and we
sample at most the whole population. The touched rows contribute at
most a/2 further deviation from half. This also covers t = 2r directly.

Summing gives E ∑ᵢ |kᵢ − r/2| ≤ 2 E D₀ + q/(2√r). Now use

    min(kᵢ,lᵢ) ≥ lᵢ/2 − |kᵢ − r/2|.

Substitution gives the claimed lower bound, even with 2 in place of
288. No assumption about independence of plan lengths and errors is
needed. For one block this gives a worst-input Ω(q log q) expected
cost whenever the score guarantee and sublinear preparation hold
on every input.
