# Reconstruct cheap prefixes from positive examples alone

[Whole addresses](GRID_PINS.md) remove the per-boundary charges and give an explicit range of growing grids.

A use of [thinning](../sampling/CORE_THINNING.md) on the **dual
of a prefix restriction**. Either an experiment on a true price
prefix can pay for itself by finding actual winners, or the prefix
can be predicted from a few of its members when it is close to
the density floor. The predictor needs no order prior, negative
examples, cardinality of the prefix or exact recursive calls.

The main conclusion for the [paid critical distributions](../prediction/PAID_DENSITY.md)
is that one can predict an ordered partition into a growing number
of equal-size price buckets, with o(n) erroneous addresses in
expectation, using o(n) expected comparisons **all between labels
in one random sample of expected size o(n)**. The number of buckets
may grow very slowly. We give a finite, pointwise inequality first.

## A nested decoder

Assume the n-label matroid M has r(A) ≥ ρ|A| on all sets, ρ>0.
Let s(A)=r(A)−ρ|A|. For positive tilt t and pins D take the
inclusion-minimal minimiser

    L(D) = argmin over A containing D of s(A) + t|A|.

Only unweighted computation is used. The objective is submodular.
For D contained in D', intersect the two minimisers for the first
problem and take their union for the second. Both have to be optimal
by submodularity. This proves uniqueness of the minimal choice and
L(D) ⊆ L(D'). In particular revealing a growing list of pins
never retracts an earlier prediction.

Fix any cheap prefix P. Let A=L(D) with D ⊆ P. Comparing the
objective to P and then to A ∩ P gives

    s(A) ≤ s(P) + t|P−A|,
    t|A−P| ≤ s(A ∩ P) − s(A) ≤ s(P).                         (1)

The last step uses s(A ∪ P) ≥ 0. Even adversarial positive pins
give the second, one-sided guarantee.

## What pays for a missed label?

On N=(M|P)* in reversed order, let vⱼ be the expected nullity
of a product sample of rate 1/j, and cⱼ its mean number of
noncoloops. For a fixed integer J≥2 define

    g(P) = max(0, max over 2≤j≤J of j vⱼ − 2 cⱼ).

All expectations here are computed from ranks. If we expose P by
linear selection, g(P) is attainable expected number of certified
**global winners** less twice the size of an exact request.
Indeed run the [discounted sample filter](../sampling/CORE_THINNING.md#pay-only-for-the-cyclic-part)
at the best rate, or abstain. A rejected label wins in M|P, hence
in M since P is a cheap prefix. The ordinary comparison overhead
is O(Jn).

By the [neighbouring-rate inequality](../sampling/CORE_THINNING.md#a-rank-inequality-between-neighbouring-rates),
cⱼ ≤ (j−1)(vⱼ₋₁−vⱼ). Thus 3vⱼ ≤ 2vⱼ₋₁+g(P) and

    vⱼ ≤ g(P) + (2/3)^(j−1) n.                              (2)

No density condition is imposed on the dual restriction.

Include each member of P among the pins independently with
probability p in (0,1). Fix k≥1 and J=floor((1−p)^(−k))≥2.
Put μ=E|P−A|/n. Then

    ρ μ^k ≤ g(P)/n + (2/3)^(J−1) + k s(P)/n + kt μ.           (3)

Indeed take k independent pin sets, with decoded sets A₁,…,Aₖ.
Let U be their union and I=P−U. Then

    nullity_N(I) = r(P)−r(P ∩ U)
                 ≥ ρ|I| − s(U)
                 ≥ ρ|I| − Σ s(Aᵢ).

The first inequality uses s(P ∩ U) ≤ s(P)+s(U). Crucially the
term s(P) cancels in this calculation. The second follows by
submodularity and nonnegativity. Each missed label in I was
unpinned in all k draws. These unpinned labels form a product
sample of rate (1−p)^k ≤ 1/J, so E nullity_N(I) ≤ vⱼ at j=J.
On the other hand E |I| is the sum over P of the kth powers of
the individual omission probabilities, hence at least n μ^k
by convexity, extending by zeros outside P. Apply (1) and (2).

The proof even bounds the expected **largest** omission over all
completions A containing the pins with s(A) ≤ b. Replace the last
two terms in (3) by kb/n and choose a worst completion separately
for each draw, counting zero omissions when none exists. If any draw fails to
admit a completion, the common omission is empty and its nullity
is trivially at least ρ times its size minus kb. This argument for the largest
omission does not need nesting.

For any fixed p and target error δ>0, with ρ≥1/2, first choose
k so that (2/3)^(J−1)<δ^k/8, then choose t with kt<δ^k/8.
If (g(P)+k s(P))/n < δ^k/8 then μ<δ. The expected number of
extra labels is bounded separately by s(P)/t.

## From sampled labels to a whole price grid

Suppose linear comparisons fail. Use the sequence from
[paid density](../prediction/PAID_DENSITY.md#where-the-new-endpoint-comes-from)
for any fixed d≥2. The actual uniform density ρ is at least 1/2.
The [prefix consequence](../prediction/CRITICAL_DENSITY.md#consequences-for-the-search)
gives E max_P s(P)=o(n). For every prescribed rank cut, E g(P)=o(n)
for fixed J. Indeed locate the cut in O(n) comparisons and run the
experiment above. The price a=d/(d−1) is at most two, all reports
are correct, and the paid obstruction applies. This is a proof of
a property of the distribution. The decoder does not locate that
cut or run the experiment. Taking expectations in (3) and using
convexity gives the same estimate with μ averaged over orders.

Here are details for using **only comparisons inside the sample**.
Fix a bucket count B and a desired total error fraction η>0. Use
one product sample of all labels at any fixed p>0. For each internal
boundary m=floor(jn/B), take the cheapest floor(pm) sampled labels
(or all if fewer). Call this set Dₘ. Decode with L(Dₘ), using one
common tilt t. Add the empty set and the full set as endpoints.
This gives nested predictions, possibly with unequal bucket sizes.

To justify replacing an unknown true rank by a sample rank, take
fixed small h>0 below 1/(2B). With probability 1−o(1) the sampled
portions of the true prefixes at m−floor(hn) and m+floor(hn)
sandwich Dₘ simultaneously for every internal boundary. This follows
from the binomial variance bound at the finitely many endpoints.
Monotonicity sandwiches L(Dₘ) as well. The expected symmetric
difference at the middle cut is at most 2hn plus the sum of the
two endpoint errors and o(n). Apply (1) and (3) at those fixed
ranks. Choosing h and δ small compared with η/B gives at most ηn
expected wrong addresses in total, by summing over boundaries.
If required, moving surplus labels to deficit buckets at most
doubles the number of errors since each surplus needs at least
that many misclassified labels.

Balanced multiselection in the sample costs O(p n log(2B)) expected
comparisons. Take B increasing, η decreasing and p log(2B) tending
to zero by a sufficiently slow diagonal choice along the sequence.
This proves the opening claim. Neither k nor J is a comparison cost
for the decoder. They enter the argument establishing its accuracy.

## Scope

The quantitative [trace method](TRACE_SLACK.md) gives bounds for
a different hard prior using its membership probabilities. The
decoder here uses just the matroid, a density floor and positive
pins. The new dichotomy is pointwise in (3), and the paid-prior
consequence uses its one-sided charge. The statement gives no
rate for increasing the bucket count on that prior. An unknown
order inside each predicted bucket can still carry a hard problem.
Obtaining the optimum in linear comparisons remains open.

[Lean](../../LinearMatroid/PrefixPins.lean) verifies the lattice,
union and common omission bounds for integer-scaled density slack,
the nesting and tilt inequalities and the price-two recurrence.
The sampling, limiting argument and grid construction are written
proofs. Run `python3 -B tools/check_prefix_pins.py` for all pin pairs
on every prefix of 168 labelled binary two-base presentations of
rank three at tilt 1/8.
