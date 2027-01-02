# When a break-even half-sample implies a profitable smaller sample

[Prefix reconstruction](../pivots/PREFIX_PINS.md) uses thinning on a reversed dual slice to recover a hidden prefix from positive examples.

We can sometimes construct a local step on two bases **before
comparing anything**. The key is to omit the coloops from the
recursive sample solve, then vary the sampling rate. A nearly
break-even half-sample with many dependencies actually helps.

Let n labels split into two independent sets. In particular
s(A)=2r(A)−|A| is nonnegative for every A. Use strict cheap-first
prices. Gain means the number of certified losers less the number
of labels sent to exact solvers. All gains below are expected,
uniformly over the input order, with O(n) further comparisons.

**Example of the test.** Suppose a fair random subset contains
some T, chosen after seeing the subset, satisfying

    E |T| ≥ n/8,         E s(T) ≤ n/65536.

Then one of the product rates 1/2, 1/3, …, 1/16 gives gain at
least n/16384. We can choose the rate from ranks alone. For T
one may use the union of all circuits in the random subset, or
any other rule. No weights are needed to verify the hypothesis.

More generally fix any q strictly between zero and one and δ>0.
If a q-sample contains a T with E |T| ≥ δn and E s(T) ≤ εn,
for sufficiently small ε depending only on q and δ, some rate
from a fixed finite list gives positive linear gain. Thus on a
sequence evading every fixed rate, **every** subset of a random
q-sample of linear size must have linear slack with high probability.
This is a one-step result. General matroids need not pass this test.

## Pay only for the cyclic part

At rate p take an independent product sample S. Put

    ν(p) = E[|S|−r(S)],    c(p) = E |C(S)|,

where C(S) consists of the noncoloops of the restriction to S.
These are exactly the labels spanned by the other sampled labels.
Compute C(S) for free. Solve just the restriction to C(S), then
restore all the coloops. They belong to every sample basis, so
this gives the exact greedy sample answer. Use the ordinary
[filter](FILTER_CHANGES.md) on the whole input. The expected
extra comparisons are O(n/p).

The [own-coin calculation](POOL_CREDIT.md#the-account-for-one-group)
gives expected rejections ν(p)/p, including sample rejections.
Thus the gain is exactly

    G(p) = ν(p)/p − c(p).

At p=1/2 this equals −E s(C(S)), since removing coloops preserves
nullity. So on two bases even this discounted half-sample can
never give strictly positive gain. The claim above says that if
it nearly breaks even and E |C(S)| is large, a smaller rate wins.

## A rank inequality between neighbouring rates

For p<b≤1 extend S to a b-sample by adding each absent label
independently with probability (b−p)/(1−p). Every newly added
label already spanned by S increases nullity by one, even when
added together. The expected number of absent spanned labels is
(1−p)c(p)/p, since the test using all the other labels ignores
the label's own coin. Hence

    ν(b) ≥ ν(p) + (b−p)c(p)/p.

Set vⱼ=ν(1/j). Comparing j with j−1 gives for j≥2

    c(1/j) ≤ (j−1)(vⱼ₋₁−vⱼ),
    (2j−1)vⱼ ≤ (j−1)vⱼ₋₁ + G(1/j).

If g is the maximum of zero and the gains through denominator J,
we get 2vⱼ ≤ vⱼ₋₁+g and therefore

    g ≥ vⱼ − 2^(1−j) n       for 1 ≤ j ≤ J.                 (1)

We used only v₁≤n. All rates and gains can be evaluated exactly
by enumerating subsets. Only the best experiment is run.

## Intersect independent witnesses

Take k independent q-samples with independent copies T₁,…,Tₖ
of the witness rule. Their intersection I is inside a product
sample of rate q^k. Submodularity and nonnegative union slack give

    s(I) ≤ Σ s(Tⱼ).

If label i occurs in a witness with probability aᵢ then
E |I| = Σ aᵢ^k ≥ nδ^k by convexity. Nullity is monotone, so

    2ν(q^k) ≥ E[|I|−s(I)] ≥ n(δ^k−kε).

Take J=floor(q^(−k))≥2. Then 1/J ≥ q^k. By (1),

    g/n ≥ (δ^k−kε)/2 − 2^(1−J).                            (2)

For fixed δ>0 and q<1 the last error eventually falls faster
than δ^k. Choose k first and then ε. For the displayed half-sample
test use k=4 and J=16. The bound is 1/16384. The same calculation
applies if each sample contains a set of size at least αn and
slack at most εn with probability at least β, by using the empty
set on failure and δ=αβ.
## Simultaneous expansion with an exponential tail

Fix q<1 positive and 0<α≤1. Choose k and ε in (2) for δ=α/4
so the right side is a positive constant γ. For a q-sample R put

    Z(R) = max over T ⊆ R of [ε|T|−s(T)].

If g<γn then E Z < εαn/4. Otherwise the maximiser, using the
empty set to guarantee nonnegative value, has mean size at least
αn/4 and pointwise slack at most εn, a contradiction. Changing
one coin changes Z by at most 1+ε since deleting one label changes
s by at most one. The bounded differences inequality gives

    Pr[∃ T ⊆ R, |T| ≥ αn, 2r(T) ≤ (1+ε/2)|T|]
      ≤ Pr[Z ≥ εαn/2] ≤ exp(−ε²α²n / (8(1+ε)²)).

Thus failure of the finite menu forces expansion simultaneously
for all large subsets, with constants independent of n. This proof
uses concentration of the optimum value alone. It needs no union
bound over subsets.

## A family with linear girth and cogirth

Take m=n/2 [lifted pairs](FILTER_COUPLING.md) with n divisible
by 256 and lift h=n/256. The rank of S is the minimum of m,
|S| and h plus the number of pairs touched. Complementing preserves
bases, and the smallest circuits and cocircuits have size 2h+2.
Charging the whole sample fails at every rate, because the expected
number of pairs touched is n(p−p²/2), a lower bound on expected rank.

At p=1/4 let D count complete pairs. Nullity is at least D−h,
and E D=n/32. When |S|≤m, each singleton of a touched pair is a
coloop, by the rank formula. Hence

    c(1/4) ≤ 2 E D + n Pr(|S|>m) ≤ n/16+3,

by variance 3n/16 and Chebyshev. Therefore

    G(1/4) ≥ 4(n/32−n/256) − n/16 − 3 = 3n/64 − 3.

This direct calculation works with a much larger lift than the
general intersection test certifies. Here the sampled labels are
independent coins. The [paired filter](FILTER_COUPLING.md) is a
different successful option on this family.

## Application and limits

The filter also works on a safe group Q, since every Q rejection
is a real decision. We may select any restriction of Q before
sampling. Thus the [unmarked reduction](POOL_CREDIT.md) can use
the best G(p) over a fixed rate menu in place of W(Q)/2, paying
the extra comparisons on the group size. This includes applying
the near-tight test to a restriction split into two independent
sets. In particular on a two-base input we may simply take Q to
be the whole matroid if the test succeeds. The gain buys progress
on that instance even when the exact sample solve must itself
be answered recursively.

There is no universal success claim for this step. For a uniform
matroid of half rank, all samples of size at most n/2 are independent.
For fixed q<1 a subset T of linear size inside a q-sample has
s(T)=min(|T|,n−|T|) of linear size with high probability. Ordinary
selection solves this example directly.

[Lean](../../LinearMatroid/CoreThinning.lean) checks the repeated
slack inequality for rank functions, simultaneous span, the
reciprocal-rate recurrence, its iteration and numerical example.
The probabilistic coupling and the algorithm are written proofs.
Run `python3 -B tools/check_core_thinning.py` to enumerate all
samples at the 15 rates for 4096 binary presentations and three
lifted-pair examples. These checks use the displayed label order.
