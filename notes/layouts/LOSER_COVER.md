# When almost everyone has a reciprocal partner

[Hidden group sizes](FLAG_LOADS.md) replace a single density with
one number per rank. Bounded deviations from decreasing group
sizes suffice for exact expected linear comparisons.

Suppose the actual optimum has h [reciprocal pairs](../prices/RECIPROCAL_PRICES.md)
on n labels. **If n−2h is bounded, exact optimisation takes expected
linear comparisons.** We need neither the optimum nor the pairs.
More generally we get a test involving a public layout and the rank
of the losing labels. There is no requirement on recursive minors.

This complements the price argument for *few* pairs. It leaves a
large middle range. Use strict cheap-first priorities throughout.
All computation except weight comparisons is free.

## A layout we can find before seeing prices

Write G for the greedy basis, L for its complement and r for rank.
For a layout (any permutation of the labels), look at all its prefixes
A, including the empty one. Pick a layout minimising

    c = max_A (2r(A) − |A|).

Compute this by unweighted search. The parameter of the
[depth scan](DEPTH_SCAN.md) on that layout satisfies

    d = max_A (r(A) − |G ∩ A|) ≤ c + |L| − r(L).                (1)

Indeed, among the |L ∩ A| losers in A, at most |L|−r(L) are outside
a fixed independent basis of L. All others fit into rank r(A).
Substitute |G ∩ A| = |A|−|L ∩ A|. No special relation between
the layout and the order of the weights is needed.

The scan inserts in layout order, keeping the optimum after each
insertion. The number of replacements crossing a layout gap equals
its deficit in (1). The recursive maximum-query simulation therefore
computes **all the prefix optima** as an update log in expected
O(n · 13^d) comparisons, trying increasing budgets and auditing its
guesses. In particular it handles an unknown bounded nullity of L
on any matroid admitting a bounded-excess layout. In contrast the
[flat prefix promise](../pivots/FLAT_PREFIX.md) concerns the weight order itself.
For example, on independent parallel pairs put one member of every
pair before all the others in weight order. The weight excess reaches
n/2 while (1) gives d ≤ 1.

## Why the reciprocal count bounds both terms

Use the **full** fundamental exchange graph at G. Each loser chooses
its latest exchangeable winner and each winner its earliest exchangeable
loser. Keep pairs choosing each other. Write p for the largest size of
a paired minor, obtainable by unweighted search. Then

    r(L) ≥ h,        c ≤ r(E) − p + 1,        p ≥ h.

For the first and third inequalities contract all unpaired winners
and delete the unpaired losers. Order the pairs by increasing winner.
The ith loser is spanned by the first i winners but not the preceding
i−1, by its fundamental circuit. Thus the losers are independent even
after contraction, and the two prefixes have the same span at each
step. This is the [paired minor argument](../structure/RECIPROCAL_WIDTH.md).
The certificate does not apply to pairs formed by dropping edges.

For the second inequality take a maximum paired minor. Realise it
by contracting r(E)−p independent labels and deleting the rest of
the omitted labels. To see this, first replace the contraction set
by a basis and then extend it together with one transversal to a
basis of M. The added elements are independent over all retained
labels, so contracting them leaves the paired minor unchanged.
List the contractions first, then each pair consecutively in the
minor's structural order, then the deletions. Every contraction
adds one to the excess, each pair adds one and takes it back, and
each deletion decreases it.

Combining the bounds gives

    d ≤ n − p − h + 1 ≤ n − 2h + 1.

Even the layout from **any** maximum paired minor works. It need
not recover a single actual reciprocal pair. The depth analysis uses
the actual order only through the rank of L. For example, in the
one-root path in [reciprocal prices](../prices/RECIPROCAL_PRICES.md) the
losers are a basis and the public pairs give c ≤ 1, so (1) still
works when h = 1.

## More than two colours

For a nonnegative rational λ define

    c(λ) = min_layout max_prefix A ((1+λ)r(A) − |A|),
    e(λ) = max_subset X (|L ∩ X| − λr(X)).

At λ = 1 the second quantity is exactly the nullity of L. For
λ = a/b, any a independent sets covering each loser b times except
for s missing incidences give e(λ) ≤ s/b. Just count incidences in
X. In fact the deficit inequality works directly without constructing
a cover. On the layout attaining c(λ),

    r(A) − |G ∩ A| = ((1+λ)r(A) − |A|) + (|L ∩ A| − λr(A)).

Hence the scan depth is at most c(λ)+e(λ). For example, with q
parallel copies per independent label, take λ = q−1, lay out whole
classes consecutively and cover the losers in q−1 transversals.
Depth is at most q−1 even though the loser nullity grows linearly
for fixed q ≥ 3.

**No slope is supplied.** For integer budget k ≥ 0 find the largest
λ ≥ 0 with c(λ) ≤ k and a layout attaining that bound. For each
permutation take the minimum of (|A|+k)/r(A)−1 over its positive-rank
prefixes, then maximise over permutations. Rank zero is trivial.
Since e is nonincreasing, this choice works whenever *any* slope
has both costs at most k. Run the audited depth scan at budget 2k.
Try k = 0,1,2,… until success. For the first k admitting such a
slope the total cost is O(n · 13^(2k)) in expectation, by geometric
summation. One may interleave the fixed λ = 1 algorithm and the
general solver to retain their bounds as well.

**Limitation.** Take m parallel classes of size two and m of size
four, all independent across classes. For every λ the full ground
gives c(λ) ≥ 2m(λ−2), while just the size-four classes give
e(λ) ≥ m(3−λ). Their maximum is at least 2m/3. Solving the classes
separately is easy. This rules out using a single global slope as
a universal argument, even before considering harder connected cases.

## Checks

[LoserCover.lean](../../LinearMatroid/LoserCover.lean) proves the scan
deficit inequality from the rank axioms for independent covers,
including fractional multiplicities, and its transfer to a larger
public slope. The link from reciprocal partners, the layout search
and algorithmic composition are written proofs. The underlying
[depth scan](DEPTH_SCAN.md) has separate partial formalisation.
[The checker](../../scripts/check_loser_cover.py) compares the exact layout
parameters, actual reciprocal count and greedy deficits on all
512 binary matrices [I₃ | A] and all 720 strict orders each.
