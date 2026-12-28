# When provisional exchanges force sorting

The [pivot plan](../exchanges/PIVOT_PLAN.md) criterion needs a choice of reference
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

[PivotCost.lean](../../LinearMatroid/PivotCost.lean) proves this implication
from covered tests on a padded list, using only the rectangle part of
separation. [The exhaustive check](../../scripts/check_pivot_cost.py) runs through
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

## Connected examples with cross-block pivots

The same asymptotic obstruction holds for **connected laminar
matroids even under the [nearly equal prefix rank promise](../pivots/FLAT_PREFIX.md)**.
Pivots can now pair labels from different blocks. Here is a more
general reason the two sorted lists survive.

Suppose a block consists of clones (every permutation within it
preserves the matroid), and its counts in all bases range over an
interval of width w. Every prefix of pivots changes the initial basis
by substituting all its incoming outsiders for its outgoing rows.
This is a basis by lifting from the planned minor. Thus the cumulative
numbers of incoming and outgoing labels in the block differ by at
most w, at **every** time.

Cut the block at any weight threshold. Let k be the smaller of the
number of expensive rows and cheap outsiders. Let u rows and v
outsiders in this block belong to the cover. If l rows leave the
block, the first

    max(0, min(k,l) − u − v − w)

uncovered outgoing rows occur in descending weight order. Indeed,
at the i-th such removal (one based), at most i+u rows have left
and at most i+u+w outsiders have entered, including this pivot.
Before the last of the displayed positions there must still be
an uncovered expensive row and an uncovered cheap outsider afterwards.
Both are in the test rectangle. All other remaining rows of the
outgoing block are in Y by swapping them with the outgoing row,
and all remaining outsiders of that block are in Z by exchanging
within the block. Thus separation is impossible. Reciprocity orders
this row against all subsequent uncovered rows **even if the incoming
endpoint is covered**. The arithmetic is checked by
`PivotCost.drift`.

Interchanging incoming and outgoing gives the ascending list of
uncovered outsiders, with l now counting incoming labels. Here Z
contains the other outsiders by symmetry with the incoming label,
and Y contains the rows by within-block exchange. These arguments
work because permutations of still active clones fix all earlier
contractions and deletions.

### One unit of shared capacity

Take h blocks of size 2r, q = hr, r ≥ 2. Give one block capacity
r+1, all others capacity r, and the root capacity q. This admits two
disjoint bases by halving every block. A set filling all block
capacities is a circuit since deleting any label makes it independent.
Any two labels can occur together in such a circuit, proving
connectedness. Each basis leaves exactly one unit unused among the
block capacities, hence w = 1.

Put the blocks in fixed consecutive weight ranges with independent
uniform orders inside. Every prefix P satisfies

    0 ≤ 2 rank(P) − |P| ≤ r + 2.

Indeed full blocks contribute at most two excess units in total
and the partial block contributes at most r plus any extra capacity
allowance, counted only once. Root truncation only lowers the upper
bound. Taking h ≥ 1/ε suffices for the promise with N = 2q.

Use the midpoint cut of each block and write lᵢ for outgoing counts.
The incoming counts differ by at most one, so both sorted lists
have length at least max(0, min(kᵢ,lᵢ) − cᵢ − 2). The lists can
occupy different positions. Allowing two subsets of pivot positions
costs 2q bits in the preceding leaf argument, giving

    2 log r · (E ∑ᵢ min(kᵢ,lᵢ) − E c − 2h) ≤ E D + (2 + 2 log e) q.

The early commitment calculation still applies. The row count in
each block differs from r by at most one, so the conditional mean
estimate for expensive rows changes by at most 1/2 and taking the
minimum with cheap outsiders costs at most another one. Also
lᵢ ≤ r+1, costing at most another 1/2 in the half-length bound.
All extra losses total O(h). For fixed h and growing r we recover
the same Ω(q log q) conclusion. This rules out relying on connected
components and the prefix promise alone to rescue early commitment.
