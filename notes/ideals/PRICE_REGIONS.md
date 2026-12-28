# Compare whole price forecasts instead of individual quotas

[Unordered prices](UNORDERED_PRICES.md) remove the cost of ordering
hidden cutoffs and allow arbitrary overlapping sets.

The [quota forecast](QUOTA_FORECAST.md) pays for the worst sampling
error at every change of tight row. We can reduce the factor h to
**√h**, including for crossing quotas on arbitrary matroids. The
trick is to check a proposed basis on the entire region where two
price forecasts differ in a particular direction.

Here is the main application. Fix n labels in strict order. Sort one
independent Bernoulli sample at rate 1/a, where a = ceil(log₂(2n)).
On any m-label minor fixed independently of the coins, we can
forecast membership with **one comparison per requested label** and
expected total mistakes over its m labels at most

    O(√(m a h log(2f))).                                       (1)

Here f is the number of cyclic flats of the original matroid and h
is the fewest runs of a nested chain of quota witnesses to the
minor's true prefix ranks, as in the earlier note. Neither the
witnesses nor h are supplied. An arbitrary smaller quota family
with this property also works. Structural search can be exponential.

In [random contractions](RANDOM_SLOTS.md) the next label conditional
on the contracted set is uniform on the remaining m labels. Use only
the set, the sample and its order to choose the forecast. Thus the
expected error over the shuffle in O(n) expected comparisons is at most

    O(√(a log(2f)) ∑ₘ E[√hₘ]/√m).

For a uniform bound H on the runs this gives O(√(n a H log(2f))).
For polynomial f it is sublinear even for H = o(n/log² n).
For a single optimum on n labels, [repair](../general/KEY_SEAL.md) gives exact
expected linear comparisons whenever

    h log(2f) log(2n) ≤ n/P²,

with P the overhead per wrong bit there. The old sufficient condition
had h². No condition is needed on the later repair minors. These
bounds can still exceed the trivial error bound on general matroids.

## 1. A stability inequality

Use positions w(x) from 1 to m for the proof. A vector p of prices
in the gaps 0 through m gives two objects.

* Hₚ consists of labels x with w(x) ≤ p(x).
* Xₚ is any greedy basis with **prices** p as costs, cheapest first.
  We allow arbitrary tie-breaking and can search over the choices.

Suppose p and t are two such vectors. Write U = {p > t}, V = {t > p}.
There is a useful reversal on U. We have Hₜ ∩ U ⊆ Hₚ ∩ U, yet

    |Xₚ ∩ U| ≤ |Xₜ ∩ U|.                                     (2)

Indeed the [inversion matching](../exchanges/INVERSION_MATCH.md) pairs a label x
in Xₚ minus Xₜ with a distinct y in Xₜ minus Xₚ satisfying
p(x) ≤ p(y) and t(y) ≤ t(x). Thus x in U implies y in U.
Common winners match themselves. No consistency of tie-breaking
between the two scans is required.

Write d(p,U) = |Hₚ ∩ U| − |Xₚ ∩ U|. Count disagreements separately
on U and V, swapping the roles in (2) on V. This gives

    |Hₚ △ Hₜ| ≤ d(p,U) − d(t,U) + d(t,V) − d(p,V).             (3)

In particular it suffices to calibrate **counts** on these two sets.
The two proposed bases could themselves differ on many labels.

## 2. Menus of ordered partitions

A public record i gives an ordered partition of the live labels into
kᵢ nonempty layers. Prices are constant within layers and nondecreasing
across them. Give the finite menu a prefix code of lengths cᵢ.
For every record j, price assignment t on it and greedy choice Xₜ,
the same predictor satisfies

    E |prediction △ G| ≤ O(√(ma Kⱼ) + |Hₜ △ Xₜ| + |Hₜ △ G|),
    Kⱼ = 1 + kⱼ + cⱼ,                                       (4)

where G is the true optimum. One may take the best comparator in
hindsight on the fixed order, independently of the sample.

For each pair i,j enumerate all regions U,V possible from merging
their two lists of layer prices. For strict p > t it suffices to use
strict interleavings, putting p first on ties, preserving layer order
within each list. Reverse the tie rule for t > p. The resulting
family Rᵢⱼ has size at most 2^(1+kᵢ+kⱼ), unrelated to the number of
possible locations of prices among m labels.

### The algorithm

Use the sorted sample S restricted to the live labels. On each record
i try every nondecreasing choice of prices at zero or immediately after
a live sample label. Only their relative order matters. Try every
greedy tie-breaking to obtain Xₚ. The algorithm knows Hₚ on S for free.

Put Bᵢ = ceil(C(√(ma Kᵢ) + a Kᵢ)) for a sufficiently large absolute
constant, for instance C = 100. Choose the record, prices and basis
minimising Bᵢ + R, where R is the smallest nonnegative number with

    |a |S ∩ Hₚ ∩ U| − |Xₚ ∩ U|| ≤ R + Bⱼ

for every j and U in Rᵢⱼ. Return the classifier Hₚ. On any queried
label, compare it with the recorded sample label for its layer.
Zero prices and comparisons to the same label are free.

### Why the selected record need not be simple

We prove below that there is a common nonnegative random variable Z
with E Z = O(√(ma)+a) such that simultaneously for all i,j,U and
all p on i, even prices unrelated to S,

    |a |S ∩ Hₚ ∩ U| − |Hₚ ∩ U|| ≤ Bᵢ + Bⱼ + Z.                 (5)

Fix j,t,Xₜ in (4) and put δ = |Hₜ △ Xₜ|. Round each t down to the
last included sample label or zero. This preserves Hₜ on S. It can
merge levels but never reverses them, so Xₜ remains available.
By (5) the rounded candidate has objective at most 2Bⱼ + Z + δ.
For the selected i,p,Xₚ and either actual comparison region against
the **unrounded** t, it follows that

    |d(p,U)| ≤ Bᵢ + Bⱼ + Z + R + Bⱼ ≤ 4Bⱼ + 2Z + δ.

The penalty for the selected record has cancelled. As |d(t,U)| ≤ δ,
(3) gives at most 8Bⱼ + 4Z + 4δ disagreements with Hₜ. Add the
distance to G and take expectations. If a Kⱼ > m use the trivial
bound m instead. This proves (4).

## 3. Concentration without a logarithm per threshold

Fix i,j and U. Inside each layer of i read its labels in U in true
order. The sampled count error for any initial segment is a partial
sum of independent increments a Bernoulli(1/a) minus one. Let Mₗ
be the maximum absolute partial sum in layer l, including zero.
For all p the error on the left in (5) is at most ∑ Mₗ.
These maxima are independent between layers.

For a layer of length r and 0 < λ ≤ 1/(4a), let W be its final
sum. For either sign the exponential of λ times the signed running
sum is a nonnegative submartingale. By the L² maximal inequality
and Cauchy–Schwarz, the expected maximum of these exponentials
for that sign is at most 2 (E exp(±2λW))^(1/2).
The [increment bound](QUOTA_FORECAST.md#no-union-bound-over-prefix-lengths)
gives log E exp(±2λW) ≤ 4λ²ra. Summing over signs and multiplying
over layers yields

    E exp(λ ∑ Mₗ) ≤ 4^kᵢ exp(2λ²ma).

For u > 0 take λ = min(√(u/(ma)), 1/(4a)). The probability that
∑ Mₗ exceeds 8√(ma u)+16a u is at most 4^kᵢ exp(−u).
Use u = 4(Kᵢ+Kⱼ)+s, s ≥ 0. A union bound over regions and records
costs at most exp(−s) by ∑ 2^(−cᵢ) ≤ 1. Thus the positive excess
Z beyond the two budgets in (5), maximised over all those tests,
exceeds 8√(ma s)+16a s with probability at most exp(−s).
Integration proves the asserted expectation. There is no union
bound over the positions of the thresholds inside the layers.

## 4. Turning quota witnesses into prices

Use all nested sequences of distinct rows from the public family.
A sequence of h rows costs O(h log(2f)) bits by a unary length and
fixed-width row indices. Group labels by the first row containing
them, with a final layer for labels never included. Omit empty layers.
Every nested sequence therefore needs at most h+1 layers.

Suppose the true sequence has row S at a prefix of length i.
By the [slack identity](QUOTA_FORECAST.md#the-deterministic-mistake-bound)
S is tight at G, all earlier losers are in S and no later winner is
in S. Hence G is greedy in layer order since every layer prefix is
tight. For a layer first entering at the cut after label i, every
winner in it has position ≤ i. Every loser has position ≥ i since
the preceding row at cut i−1 contains all preceding losers. Use
price i if label i wins and i−1 otherwise. For the initial row use
zero, for the final never-included layer use m. These prices are
nondecreasing, classify exactly G and admit Xₜ = G. Apply (4).

More generally suppose the sequence has slack at most d at every
prefix. The same price rule makes at most 2d errors per layer by
the same two cuts. G falls short of rank on each layer prefix by
at most d. [Promoting these nested prefixes](../cuts/ZERO_FIRST.md) yields
a layer-greedy basis differing from G by at most 2hd bits. Thus the
same bound (1) holds with an additive O(hd), even if exact prefix
witnesses are unavailable in the family.

## Checks

[Lean](../../LinearMatroid/PriceRegions.lean) proves (2) from the rank
matching, (3) with error allowances, rounding on sample labels and
the cancellation of the selected record's budget. The statistical
bound and application to quota chains are written proofs.
[The executable check](../../scripts/check_price_regions.py) enumerates two-layer
forecasts and fits with a common penalty on small binary matroids.
