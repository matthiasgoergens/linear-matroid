# Predict only the uncertain part of the sample

[A second sampling experiment](BAND_EDIT.md) crosses the scalar barrier below by exploiting rank monotonicity across two laws.

**70.95% retention suffices on two bases.** The earlier
[bounded insertion argument](DEEP_VICTIMS.md) needed 71.1%.
There is also a barrier at **70.94%** for the numerical argument,
even allowing nonlinear sampling rates in a broad class. The
barrier concerns the inequalities used here. We have no construction
of hard matroids attaining it.

On every input given as two disjoint bases of size r, suppose in
expected linear comparisons we can choose r labels X and any
matroid Q on X such that

* every greedy loser in Q loses globally on every run,
* E rank(Q) ≤ 0.2905 r on each strict input order.

Then every matroid admits exact Las Vegas optimisation in expected
linear comparisons. In particular we can use the
[retention certificate](../adaptive-tests/THIN_RESTRICTION.md)
with at least 0.7095 r retained in expectation. Constructing such
pools in general remains open. Structural computation is free.

## 1. A stronger replay inequality

Write d = 0.2905. By predicting the complement of X, then using
[shared padding](../structure/SHARED_PADDING.md), we have a linear
comparison predictor with expected bit error at most d plus
arbitrarily little on **every matroid**, including all minors.
Indeed each missed winner in X wins in Q and the number of
false positives equals the number of misses.

Fix a prior and product sample S. Train before seeing S by
[decision replay](TILT_PAIR.md#2-replay-for-decisions-including-absolute-error).
Given the training history H and then S, let mᵢ be the posterior
probability of guessing the sample membership bit wrong using
the better of the two guesses. For any fixed ζ > 0 we can ensure

    E Σ_{i in S} φ(mᵢ) ≤ ζ n,      φ(m) = max(m−d, −m).       (1)

Unlike the usual m−d, a perfectly predictable bit contributes
zero. It cannot subsidise bad predictions on the other labels.

To prove this, consider a continuation **after** H and S.
Provisionally contract the guessed winners and delete the guessed
losers on all labels with 2mᵢ ≤ d. Predict on the remaining minor.
On these remaining labels the two true greedy answers differ on at
most as many positions as the number of wrong forced bits, by
[batch forcing](../prediction/BATCH_SPILL.md). Score the continuation
only on the remaining labels, so each wrong forced bit costs at
most one. The expected error on this part is at most d times its
expected size plus the expected sum of mᵢ on forced labels plus
arbitrarily small linear slack.

The replay guarantee bounds expected total absolute movement of
posterior membership probabilities under *any* such continuation by
arbitrarily little times n. Its cost is uniformly linear since the
predictor works on all inputs. The remaining set is known given H,S,
so its initial sum of mᵢ is at most the continuation's error plus
that movement. Subtract d times the remaining size and the sum of
forced errors to obtain (1). This argument also allows arbitrary
choices of forced bits after H,S, charging their expected actual
spill instead of the upper bound by mistakes. No provisional
decision is used in the exact solver.

## 2. Matched sampling with the new price

Use [posterior rate preparation](MATCHED_RATES.md#2-choosing-the-rates-before-the-final-sample)
on an n-label matroid of rank k. Replace 1.1 by 1.16 and use (1)
as the terminal training guarantee. The same squeeze holds with
coefficient 1.16, as checked in Lean. Use the same backwards choice
of comparison budgets, with the Lipschitz factor 1.16/a in place
of 1.1/a. To cap training depth, truncate at a sufficiently large
constant times n. On overflow the aggregate price is bounded by n,
so the added expected loss can be absorbed in ζ.

Condition on H. For each i write Y for the posterior probability
given S that i survives its filter test, even when absent. Write
q = E_S Y and m = min(Y,1−Y). Neither Y nor m uses the coin at i.
Let p be the actual rate and p⁰ = min(1,1.16 q). Thus

    E Σ |p−p⁰| ≤ ζn,       E Σ p E_S φ(m) ≤ ζn,
    Σ p q ≤ k.

For each order let f be its probability of filter survival over S,
and put z = E[f 1{f ≥ 1−η} | H] for fixed tiny η. From
[bounded insertions](DEEP_VICTIMS.md#3-use-the-posterior-floor-instead-of-one-bit-victims)
we have z ≤ q and E_S (z−Y)₊ ≤ η. Put g = E_S φ(m)+2η. Then

* If z ≥ 1/2, g ≥ 1−q−d and g ≥ q−1. The first bound follows
  from E_S m ≥ 1−q−2η, the second from m ≤ 1−Y.
* If z ≤ 1/2, g+d ≥ 0 and (1−z)(g+d) ≥ z(1−q), by the
  same posterior chord applied to φ(m)+d ≥ m.

With b = 1.844 and c = 1.248 the scalar inequality is

    1−z−p⁰ + b(p⁰q−d) + c p⁰ g ≥ 0.00015.                   (2)

On the high side use 1−q−d until the rate caps, then q−1.
On the low side use the chord directly through q = 0.408.
Above that use 1−z+c p⁰(g+d) ≥ 2s−u whenever s² ≤ u ≤ c p⁰(1−q),
by completing the square in 1−z. Take (s,u) equal to (0.59,0.349),
(0.54,0.30), (0.47,0.23) on the successive intervals ending at
0.55, 0.7, 0.8. Above 0.8 use 1−z ≥ 1/2.
[Lean](../../LinearMatroid/TrimReplay.lean) checks (2) exactly.

Count gain as certified losers less all paid recursive labels.
The [insertion search](DEEP_VICTIMS.md#1-a-pointwise-filter-theorem)
guarantees expected gain at least E Σ(1−z−p) − 3ηn. Replacing
p⁰ by p in (2) costs at most 3|p−p⁰| since |g| ≤ 1 for small η.
Summing yields

    gain ≥ b(d n−k) + (0.00015−5ζ−6η)n.

At ζ = η = 10⁻⁶ this gives strict slack above b(d n−k)+n/8000.
Use the [same finite game](DEEP_VICTIMS.md#4-pay-for-every-request)
with bounded insertion witnesses and uniform release allowance to
keep this last bound on every order. Apply it to Q conditionally,
then average. The expected surplus is at least r/8000. The reversed
dual [two-base reduction](../projections/PARTIAL_STEP.md) and recursion
on all paid requests and the residual give expected child volume at
most 1−1/32000 times the parent size. Generate the recursion with
mathematical answers first. The summable volume gives almost sure
termination and the claimed expected cost. The [hidden-cut version](BUCKET_PATCH.md)
uses the same b,d, sampling allowance 1/8000 and prediction target
(1−2d)r = 0.419r.

## 3. A barrier for tuning the rate

Raise the allowed error to D = 0.2906. Consider **any** continuous
nondecreasing rule p(q) ∈ [0,1] with p(q)/q nonincreasing for q > 0.
This includes all clipped proportional rules. The following scalar
data are possible under the numerical constraints alone, even when
the filter is perfectly stable given the order, so z = Y = q in
the posterior calculation. Here averages are across labels.

    E[p q] ≤ D,
    E[p max(min(q,1−q)−D, −min(q,1−q))] ≤ 0,
    E[p+q] ≥ 1.                                                (3)

Thus even with zero replay loss and no extra cost for finding
victims, these scalar constraints cannot force positive surplus
at rank fraction D. This does not address changing the rate based
on additional features or combining constraints from different
experiments on the same problem.

**Construction.** Fix h = 0.82. If p(h) ≤ 1−h take a single
q ≥ h with q+p(q) = 1 by continuity. The tests follow immediately.
Otherwise write R = p(h) > 1−h. We use a second point l < 1/2
with P = p(l) and l+P < 1. Put

    A = h+R−1,    B = 1−l−P.

Give l and h masses proportional to A and B respectively. This
makes the last constraint an equality. On our two points the error
price is just min(q,1−q)−D, since both minorities exceed D/2.
The two remaining tests are

    A(D−Pl) + B(D−Rh) ≥ 0,
    AP(D−l) + BR(D−1+h) ≥ 0.                                   (4)

First check a family of reference rates, using slope s in
[0.412,2.5] and

    l = 0.48−0.102s,      P₀ = sl,       R₀ = min(1,sh).

Throughout, 1−h < P₀ < h and l+P₀ < 1. Both inequalities (4)
are strict at the reference rates. Before the cap cancel h−l
from the first left side to get D(1+s)−s(l+h−(1+s)lh).
Cancel s from the second. After the cap substitute R₀ = 1.
These four cubic inequalities and the weight bounds are checked
in Lean and by an [independent rational calculation](../../experiments/trim_barrier.py).
The latter subdivides until all coefficients of
(1+x)ᵏ f((a+bx)/(1+x)) are positive for the degree-k polynomial
on each interval [a,b].

Now choose s with p(l)=sl if possible. Then R ≤ R₀ by the ratio
assumption. Decreasing R preserves (4). Indeed the normalised
rank cost (APl+BRh)/(A+B) has derivative in R of sign h−P,
and the fraction AP/(AP+BR) of sampled mass at l only falls.
That point has the larger minority probability.

If no root exists, continuity gives two cases.

* If p(l) < sl throughout, use s = 0.412. First decrease P to
  p(l) holding R₀ fixed. The normalised rank cost has derivative
  in P of sign l−R₀, positive here. The low sampled fraction
  decreases too. Then decrease R as above.
* If p(l) > sl throughout, use s = 2.5, so l = 0.225.
  If l+P ≥ 1 use l alone. Otherwise first increase P at R₀ = 1.
  The rank cost decreases since l < R₀, and both minorities
  are below D. Now decrease R as before.

This proves (3). In particular getting from 70.95% to 70.94%
by these scalar tests alone would require leaving this class of
rate rules. The two-point example has no claim to be a hard prior
on actual matroids.

## Verification scope

Lean proves the free-label forcing bound from matroid ranks, the
replay arithmetic, rate squeeze, scalar margin, final slack and
the polynomial part of the obstruction. The training, recursion,
continuity and mixture arguments are written proofs.
