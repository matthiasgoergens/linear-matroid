# One cutoff per set, without paying for their order

[Fitting local cutoffs](../rivals/BLOCK_FIT.md) uses the owner histogram to fit many overlapping blocks without sorting a global sample, given estimates of regional counts.

[Sampling demand on hidden lists](../adaptive-tests/LAYER_DEMAND.md) allows asymmetric
eligibility among winners inside tight layers. It applies to
overlapping quota sets even when the lists are unknown.

[Making groups interchangeable](GROUP_PRICES.md) has an exact error
formula and costs at most two wrong bits per hidden price exception.

Suppose a public family of f sets can explain why the greedy basis
rejected certain labels. We need only an explanation on the actual
input, and it can use **overlapping** sets in an unknown order.

Call a set A tight if the true minimum basis G takes r(A) members of
it. Say it covers a loser y in A if it is tight and **all** its
winners are cheaper than y. Among subfamilies of k sets let eₖ be
the fewest uncovered losers. The algorithm knows neither G nor k.

**Theorem.** Sort an independent rate 1/a sample of the original
n labels once. On an m-label matroid with strict weights fixed
independently of this sample, the forecast uses at most one comparison
per requested label. The expected number of wrong bits if all m are
requested is at most

    O(minₖ [ eₖ + √(ma (1 + k log(2f/k))) ]).                    (1)

Take k log(2f/k) to be zero at k = 0. The sets can be any subsets of
the live labels. Unweighted work, including enumeration, is free.

In particular with f sets covering every loser, the bound is
O(√(ma(1+f))). The [ordered price result](PRICE_REGIONS.md) could
pay an extra √(log f) for describing an arbitrary activation order.
Here we also drop the requirement that the witnesses be nested.

For example, if a matroid is defined by f upper quotas, every
loser is covered. Its fundamental circuit violates some quota.
Minimality forces the entire circuit inside that row and its size
to be one more than the cap. The other circuit members are cheaper
winners, filling the row. Thus every minor has a presentation
using at most f rows too. For contraction keep a basis of the
contracted set fixed and subtract its occupancy in each row.
Restriction just intersects with the live set.

With a = ceil(log₂(2n)) the shared sort costs expected O(n)
comparisons. In the [random contraction problem](RANDOM_SLOTS.md)
the next label is conditionally uniform given the earlier contractions,
so the total expected mistakes are O(√(na(1+f))) by summing 1/√m.
This is sublinear for f = o(n/log n). For a single optimum,
[repair](../general/KEY_SEAL.md) gives exact expected linear comparisons when

    eₖ = O(n/P),    1 + k log(2f/k) = O(n/(P² log(2n)))

for some k, with P the repair overhead there. Here the sets need
only cover this one optimum. The result leaves the arbitrary
matroid problem open. For instance, one set per independent
parallel pair already makes this estimate vacuous.

## Why a minimum of prices works

Use positions w(x) in the true order for analysis. Take the chosen
tight sets and put a cutoff at the position of the last winner in
each, using zero when it has none. Give unneeded sets cutoff m.
Include a fallback set of all labels at price m. Let t(x) be the
minimum of the cutoffs containing x.

All winners satisfy w(x) ≤ t(x). Covered losers fail this test.
Moreover G is greedy in increasing order of **t**, with suitable
tie-breaking. Indeed every tight set containing a loser contains
every winner exchangeable for it. Otherwise the exchange would
exceed the rank of that set. Hence every exchange b → y satisfies
t(b) ≤ t(y), and the true order can break ties. Equivalently,
every proper price prefix is a union of tight sets, hence tight.

This explains the additive eₖ. The threshold classifier Hₜ contains
G and has only eₖ extra labels, while we may choose the price-greedy
basis Xₜ to be exactly G.

## A more general forecast

Each public record i has kᵢ ≥ 1 unknown cutoffs and a nonempty
subset of their indices for each label. Give it a prefix code of
length cᵢ. Its price p(x) is the minimum of the designated cutoffs,
or the maximum if the record calls for that. Even a separate min
or max choice at each label works. The positions and order of the
cutoffs are unknown. Write Kᵢ = kᵢ + cᵢ + 1.

For any fixed record j with prices t, and any price-greedy Xₜ,
the same algorithm gives

    E |forecast △ G| ≤ O(√(ma Kⱼ) + |Hₜ △ Xₜ| + |Hₜ △ G|).       (2)

For (1) encode k in unary followed by the index of a k-subset of
the family, then use those k cutoffs and one fallback. The usual
binomial bound gives K = O(1 + k log(2f/k)). An unordered partition
is the special case of one eligible index per label.

Use the [price-region algorithm](PRICE_REGIONS.md#2-menus-of-ordered-partitions)
unchanged except for the price records and the absolute constant
in the budget. In detail, try every record i, place each of its
cutoffs independently at zero or after a sampled label, and try
every price-greedy tie-breaking Xₚ. For i,j let Rᵢⱼ contain every
set {p > t} or {p < t} from the two records. Enumerate these using
weak orders of their cutoffs alone. Put

    Bᵢ = ceil(10⁶ (√(ma Kᵢ) + a Kᵢ)).

Minimise Bᵢ + R where R is the least nonnegative allowance making

    | a |S ∩ Hₚ ∩ U| − |Xₚ ∩ U| | ≤ R + Bⱼ

for every j and U in Rᵢⱼ. Only the sorted sample S is needed to
evaluate this. Use the selected threshold at the requested label.

Rounding cutoffs down to sample positions commutes with min and max.
This preserves the comparator's sample classifications and never
reverses prices. Thus by the [cancellation argument](PRICE_REGIONS.md#why-the-selected-record-need-not-be-simple)
it suffices to prove that simultaneously

    | a |S ∩ Hₚ ∩ U| − |Hₚ ∩ U| | ≤ Bᵢ + Bⱼ + Z,               (3)

for a common nonnegative Z of expectation O(√(ma)+a). If a Kⱼ > m
use the trivial bound m in (2).

## A trace bound without sorting

Fix records i,j, put d = kᵢ+kⱼ, and restrict attention to any s
labels, allowing repetitions. Count traces of Hₚ ∩ U, allowing
**independent** prices for the classifier and for the region.

For a table of minima over specified subsets of d indices, the
histogram of the chosen indices determines the entire table.
Break ties by index. Among all eligible choices the true choices
uniquely minimise the sum of the positions in this strict order.
Any alternative with the same histogram has exactly the same sum.
The proof for maxima is identical. There are at most binom(s+d,d)
possible histograms, by allowing a slack count.

* For the classifier send one minimum and one maximum histogram,
  each on the labels of the corresponding type. Given the resulting
  owner of each label, classification in each owner's fibre is a
  prefix in the fixed true order. One further histogram of prefix
  lengths suffices.
* For the region send the two owner histograms on each side.
  Each label now compares two specified owners. To record which
  owner is smaller send a single further minimum histogram on
  these pairs. For p > t order all p indices before t indices on
  ties, so a t minimum means strict inequality. Reverse this rule
  for p < t. The input order within each side remains consistent.

Thus there are at most 2 binom(s+d,d)^8 traces. This is the step
that avoids k! orders. Counting all full traces once would still
waste a logarithm when s is large.

## Sampling bound

Here are details to avoid a logarithmic loss at small sample rates.
For fixed i,j let F be the class just counted on the m labels.
On any r positions with uniform mass, a δ-separated family of N
traces in normalised Hamming distance satisfies

    ln N ≤ 512 d ln(8/δ),    0 < δ ≤ 1.

Indeed s = ceil((2 ln N+1)/δ) independent draws distinguish every
pair with positive probability by a union bound. Apply the trace
bound and binom(s+d,d) ≤ (e(1+s/d))^d. With z = (ln N)/d this gives
z ≤ 1 + 8 ln(4e(1+z)/δ). Use ln(1+z) ≤ z/16 + ln 16.

For independent fair signs on these r positions the expected
supremum of the absolute signed counts over F is O(√(rd)), with
constant below 10⁴. To see this, take maximal separated nets at
distances 4^(−l) for l ≥ 1, starting at level zero with one trace.
Approximate each trace by a nearest net point at each level.
Consecutive approximations differ on at most 5r·4^(−l) labels.
There are at most exp(1024 d ln(8·4^l)) pairs of net points at
that step. The exponential moment bound cosh(u) ≤ exp(u²/2)
bounds the expected maximum absolute signed difference over N'
such pairs by √(10r·4^(−l) ln(2N')). Sum over l, using
∑ 2^(−l)(l+1) = 3 for l ≥ 1, and add √r for level zero.
The nets become exact once the distance is less than 1/r.
The empty restriction costs zero.

Let Dᵢⱼ be the largest left side of (3) for this pair. Replace the
population counts by their expectation from an independent second
sample and apply Jensen. Conditional on the symmetric difference,
the two samples' difference has independent fair signs there. Its
expected support size is at most 2m/a. The signed bound and
Cauchy–Schwarz give E Dᵢⱼ ≤ 2·10⁴ √(ma d).

Finally reveal the m coins in turn in the conditional expectation
of Dᵢⱼ. Changing one coin changes the supremum by at most a.
The martingale increments have absolute value at most a and
conditional variance at most a, since the two conditional outcomes
differ by at most a and have probabilities 1/a and 1−1/a.
The same [exponential moment argument](QUOTA_FORECAST.md#no-union-bound-over-prefix-lengths)
gives excess at most 2√(ma u)+4au except with probability exp(−u).
Use u = cᵢ+cⱼ+s and sum over records by the prefix code inequality.
The positive excess beyond the budgets therefore has the required
expectation, proving (3).

## Verification

[Lean](../../LinearMatroid/UnorderedPrices.lean) proves histogram uniqueness,
the fibre count implication and the price inequalities from tight
row closure. The [earlier module](../../LinearMatroid/PriceRegions.lean)
proves stability and the budget cancellation. The statistical
arguments remain written proofs. [The small check](../../scripts/check_unordered_prices.py)
enumerates two binary matroids, all orders and sample masks and
checks the hidden row construction and the calibration inequalities.
