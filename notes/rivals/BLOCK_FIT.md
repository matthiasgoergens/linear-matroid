# Fit overlapping cutoffs from counts alone

[Restoring one key](../packets/BLOCK_RESTORE.md) bypasses the regional counts when local cutoffs work on a sequence of sampled orders.

The [tight endpoint test](TIGHT_QUOTA.md) left a decoding problem.
After sorting small blocks, a short message specifying their last
winners would reveal almost everything. Can we get the winners
without being sent that message?

**Yes, under near independence.** In fact we can let the blocks
grow, so the error fraction tends to zero with a *fixed* linear
comparison budget. We sort only a sample in each block. The sample
comes with no membership bits.

Take a known prior on strict orders of n labels, minimum basis G,
pᵢ = Pr[i ∈ G], and Δ = Σ h₂(pᵢ) − H(G) in bits. Use any fixed
number d of public layouts. Suppose every loser is explained by
some interval in some layout. This means the earlier winners in
that interval already fill its rank. In particular this holds
for every matroid presented by upper quotas on intervals in those
layouts. It includes any fixed number of laminar families taken
together, provided their joint constraints describe a matroid.

* With O_d(n) comparisons the expected Hamming error is at most

      O_d(n / P)     whenever P ≥ 2 and Δ ≤ n / P²³,            (1)

  for integer P with P³ ≤ n. Add O(u) if the expected number of
  unexplained losers is u. In particular Δ = o(n) and u = o(n)
  suffice for o(n) error. The constants do not depend on P.
* Put H = 1 + log* n and P = ceil(H log₂²(2H)). If Δ = O(n/P²³)
  and u = O(n/P), there is an **always correct** algorithm with
  expected O_d(n) comparisons, averaging over the prior and its
  own coins. Apply [one-shot repair](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
  with the [general solver](../general/FUTURE_TREES.md) at
  L = O(H log₂(2H)), so each error costs O(P) in expectation.
  The same derivation of (1) allows a constant in the hypothesis
  on Δ, adjusting the implicit cost constant. Handle bounded n
  by sorting. No distributional assumption is made on repair minors.

The exponent 23 is a sufficient bound from the calculation below.
The algorithm may use exponential unweighted work. It needs the
marginals for prediction, and a choice of accuracy scale for (1).
The exact corollary uses the displayed P determined by n.

## A decoder for arbitrary overlapping blocks

Use any family of g nonempty public blocks of size at most b on
a population of at most n labels. Every label belongs to between
one and d blocks. No matroid is needed. Given the actual order w
and one cutoff per block, accept a label if it is at or before the
cutoff in **every** incident block. Use strict global positions for
w and gaps 0 through n for the cutoffs. A classifier A thus tests
w(x) ≤ a(x), where a(x) is the smallest incident cutoff.

We first describe the sets on which we need accurate counts.
For two arbitrary cutoff tables form

    U(a,c) = {x : a(x) > c(x)}.

Let F contain all these regions. They can be enumerated before
seeing any comparisons. Only the relative priorities of two copies
of every block matter. For each label give ownership to its cheapest
incident copy, putting first-table copies first on ties. Membership
in U is exactly ownership by the second table. As in the
[minimum histogram argument](../ideals/UNORDERED_PRICES.md), the
owner counts determine the assignment. Under the first strict
priority order, changing any owner's identity can only increase
its position, whereas preserving all counts preserves their sum.
Consequently

    |F| ≤ binom(n+2g, 2g).

Two classifiers A,C on the **same actual order** satisfy

    |A △ C| = |A ∩ U(a,c)| − |C ∩ U(a,c)|
            + |C ∩ U(c,a)| − |A ∩ U(c,a)|.                    (2)

Indeed any label in A but not C must have the larger cutoff in A,
and conversely for C but not A. This is why overlapping blocks
do not require guessing how their cutoffs interleave.

Supply any target counts t(U) for U in F. Let

    D = max_U | |G ∩ U| − t(U) |,
    e = min_A |G △ A|,

where G here denotes just the desired bits on this population.
Both quantities are hidden. If all local orders are known, choose
a classifier minimising the largest count discrepancy from t.
Its score is at most D+e by testing the best classifier. Equation
(2) gives at most 4D+5e errors against G.

### Keep the comparison bill linear

Take m = ceil(n/log₂(2b)) independent uniform draws with replacement
from n positions, padding with unused positions if necessary. Sort
the sampled labels within each block. Total comparison cost is
O(dm log₂(2b)) = O(dn) for b ≤ n. Ignore duplicate occurrences
during sorting, retaining their multiplicities for counts.

Enumerate one sample prefix per block and use (2)'s fitting rule
with counts replaced by n/m times the number of sampled occurrences
accepted in U. Each prefix is implemented by its last sample label,
or bottom if empty. Every possible true cutoff table has the same
training bits as one such choice by rounding down independently.
No comparison between cutoffs of different blocks is required.
Apply the fitted table to the full population in at most dn more
comparisons.

Fix the actual input before sampling. Write Z for the largest
absolute difference between training and full counts over all U
and all classifiers. There are at most (b+1)^g distinct classifier
masks for this input. Each count is a sum of bounded independent
observations after scaling. Thus

    E Z ≤ n √(ln(2 |F| (b+1)^g) / (2m)).

Indeed each signed error has exponential moment at parameter λ
at most exp(λ² n²/(8m)), by the bounded-variable moment bound
(integrate tilted variance at most 1/4 twice). Sum over all signs
and choices, take logs and optimise λ. This uniform estimate
includes even the fitted table chosen after sampling.

The best classifier has training discrepancy at most D+e+Z, so
the fitted one has full discrepancy at most D+e+2Z. Comparing
the two in (2) and paying e gives the pointwise error bound

    4D + 5e + 4Z.                                              (3)

No sample labels were required to be representative of winners
conditional on the transcript. The uniform estimate is taken with
the input fixed and concerns only counts of candidate classifiers.

### Supplying the counts

Use t(U) = Σ_{i ∈ U} pᵢ. Under independent product bits the same
moment argument bounds the exponential moment of D by
2|F| exp(λ² n/8). Under the true law, apply Jensen to the exponential
divided by the likelihood ratio against the product law, obtaining

    E D ≤ √(n (Δ ln 2 + ln(2|F|)) / 2).

This argument needs only the divergence of the desired bits from
the product coins. The count rule also works with other sources of
uniformly accurate counts. The comparison step never uses Δ.

When g ≤ d ceil(n/b), the binomial bound gives ln(2|F|) =
O_d((n/b) log(2b)). Hence (3) costs in expectation at most

    5 E e + O_d(√(nΔ) + n log₂(2b)/√b).                        (4)

This already applies to arbitrary matroids and arbitrary blocks.
For e it suffices to count losers that are not after every winner
in any one incident block. Just put the cutoff at each block's
last winner. Empty winner lists use bottom.

## Quantitative endpoint bound

Keep the labels with pᵢ in [δ,1−δ] and guess the majority elsewhere
at expected cost ≤ δn errors. Form consecutive blocks of size b
in each induced layout, with a possible shorter final block. For
the proof only, condition on all omitted bits. Intersect all
intervals with the retained population and subtract the omitted
winner counts from their rank quotas, keeping the smallest quota
on duplicate intervals. The retained bits are feasible. Their mean
conditional divergence from the original product coins is at most
Δ by the chain rule. Ignore quotas at least their interval size.

In one layout the expected number of distinct right endpoints of
tight intervals of length at least k is bounded by

    O(n / √(kδ) + √(nkΔ)).                                     (5)

This is [the window argument](TIGHT_QUOTA.md#count-endpoints-instead-of-intervals).
The atom bound there is O(1/√(kδ)) since 1−δ ≥ 1/2. A separate
argument avoids exponential dependence on k for short rows.

At position j take the last k bits through j, truncated at the
start of the layout. Given the omitted bits and the history before
this window, let K be the divergence in bits of the actual window
law from its product law. Let V mean that some short row ending
at j is violated. Its product probability is at most K ln 2 since
the actual law avoids V and K ≥ −log₂(1−Pr_product[V]).

Under product coins any pattern attaining equality in a nontrivial
short row ending there can be sent into V by adding one absent
member of that row. Choose one such addition deterministically.
At most k inputs lead to each output, and an input has probability
at most 1/δ times that of its output. By Pinsker the conditional
actual chance of any such equality is at most

    (k/δ) K ln 2 + √(K/2).

The sum of mean K is at most kΔ by window congestion. Consequently
the expected number of short right endpoints is at most

    (k²/δ) Δ + √(nkΔ/2).                                      (6)

Reverse the layout for left endpoints. Equations (5) and (6) count
all tight endpoints without listing the tight rows.

A retained explained loser still has a tight interval with all its
retained winners cheaper. If its block in that layout is contained
in this interval it is correctly classified by the last-winner
rule. Otherwise an endpoint cuts its block, at a cost of at most
b labels per endpoint. Thus

    E e ≤ u + O_d(b (n/√(kδ) + √(nkΔ) + k²Δ/δ)).

Choose δ = 1/P, b = P³, k = P⁹. With Δ ≤ n/P²³ the three terms
after multiplication by b are at most n/P, n/P⁴ and n/P.
Also log(2b)/√b = O(1/P). Combine (4) with the majority guesses
to prove (1).

## What remains open

A hard prior with substantial dependencies can make the count
forecasts inaccurate. Even with accurate counts, finding public
blocks in which most losers follow all winners remains open for
arbitrary matroids. The proof uses no upper bound on the number
of tight intervals, and the decoder does not receive their names.

[Lean](../../LinearMatroid/BlockFit.lean) checks the deterministic
two-region fit bound for integer counts, sample rounding, the
two-colour tie rule and the one-bit push into a violated row.
It uses [price accounting](../../LinearMatroid/PriceRegions.lean).
[Histogram uniqueness](../../LinearMatroid/UnorderedPrices.lean)
and [window congestion](../../LinearMatroid/TightQuota.lean)
are also checked separately. The probability bounds and their
composition with repair are written proofs.


[Small exhaustive checks](../../scripts/check_block_fit.py) enumerate
two overlapping block systems on four labels. They test the region
family including cutoff ties, (2), sample rounding, (3) for every
minimiser and uniqueness with perfect full-sample counts.
