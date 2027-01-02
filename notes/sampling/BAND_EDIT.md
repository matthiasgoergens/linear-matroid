# Compare two sampling experiments and pay for one

[Nested certificates](POOL_FEEDBACK.md) further reduce sufficient retention to 70.5% by saving part of the sample bill.

The [single-rate obstruction](TRIM_REPLAY.md#3-a-barrier-for-tuning-the-rate)
at 70.94% can be crossed. The new sufficient two-base retention
fraction is **70.938%**. The numerical gain is small. The point is a
new inequality between experiments on the same matroid, valid even
when the rates change in both directions and the new filter behaves
quite differently from the old one.

On every input given as two disjoint bases of size r, suppose we
can choose r labels X and a matroid Q on X in expected linear
comparisons such that every loser in Q loses globally and

    E rank(Q) ≤ 0.29062 r.

Then every matroid admits exact Las Vegas optimisation in expected
linear comparisons. In particular the [retention construction](../adaptive-tests/THIN_RESTRICTION.md)
suffices with expected retention at least 0.70938 r. We have not
proved this hypothesis. All expectations in the conclusion are
on each strict input order. Structural computation is free.

## 1. An edit lemma for arbitrary rates

Fix any posterior on strict price orders. Use a fresh independent
product sample of rates p. Write qᵢ for the probability that i raises
rank over its cheaper sampled predecessors, averaged over both the
order and the sample. This test ignores i's own coin. Thus

    expected sample rank = Σ pᵢ qᵢ,
    expected sample size plus number of ordinary survivors = Σ (pᵢ+qᵢ).

Pick a floor a in (0,1). First raise all rates below a to a, giving
rates P. Then lower the rates of all labels with **original** qᵢ ≤ a
to a, giving rates R. Let u,v denote the respective new survival
probabilities. These are hypothetical experiments under the same
posterior. We learn nothing between them.

**Lemma.** With

    s(p,q) = p−a                         if p ≤ a,
             (p−a) max(0,1−q/a)          otherwise,

we have

    Σ (Rᵢ+vᵢ) ≤ Σ (pᵢ+qᵢ−s(pᵢ,qᵢ)).                           (1)

In particular if no rates start below a, we save whenever p > a > q
on some labels. We need not know where the extra survivors caused
by thinning will appear.

**Proof.** Coupling by uniform coins gives u ≤ q and u ≤ v, but
there need be no ordering between q and v. Since R ≤ P, expected
rank cannot increase. Therefore

    a Σ (v−u) ≤ Σ R(v−u) ≤ Σ (P−R)u ≤ Σ (P−R)q.

Sum over labels throughout. Charge the new survivors at this price,
using Σv ≤ Σq + Σ(v−u). The saving per label is at least
p−R−(P−R)q/a, exactly s. Raising rates **before** thinning ensures
that even an extra survivor at a previously rare label costs at
least a in the rank calculation.

For example in the old obstruction at slope 1.16 the two q values
are 0.36168 and 0.82. The low group has rate 0.4195488 and about
77.9% of the mass. The unedited sample size plus survivor count
equals n in the scalar example. With a = 0.39 the second experiment
would save over 0.00167 n by (1). This calculation applies if the
numbers arise from an actual posterior. No such realisation is assumed.

## 2. Mix the edited sample with the bounded insertion search

Set

    d = 0.29062,  b = 1.8432,  c = 1.242,  a = 0.39,  w = 0.14.

Use [trimmed replay](TRIM_REPLAY.md#1-a-stronger-replay-inequality)
at the new error allowance d. As there, the two-base hypothesis
gives the required predictor on every minor by shared padding.
The matched rate multiplier stays 1.16. Use the following notation
from that argument on a rank k input of size n, conditioned on
the preparation history.

* The ideal rate is p⁰ = min(1,1.16 q). The actual p is bounded
  away from zero and one. E Σ |p−p⁰| ≤ ζn.
* Given the sample mask, let m be the posterior minority probability
  of the survival bit. Put g = E_S max(m−d,−m) + 2η.
  Then E Σ p g ≤ (ζ+2η)n by replay on the uncertain positions.
* For the fixed-order survival probability f, let
  z = E[f 1{f ≥ 1−η}] over orders. We have 0 ≤ z ≤ q ≤ 1.
  When z ≥ 1/2 we have g ≥ max(1−q−d,q−1). When z ≤ 1/2
  we have g+d ≥ 0 and (1−z)(g+d) ≥ z(1−q).

Choose the branch before sampling, with no further training.

* With probability 1−w, buy the sample at p and perform the
  [bounded insertion search](DEEP_VICTIMS.md#1-a-pointwise-filter-theorem).
  Counting certified losers less all paid labels, expected gain
  is at least Σ(1−p−z) − 3ηn.
* With probability w, buy the sample at R and use only ordinary
  Karger filtering. Expected gain is at least Σ(1−p−q+s(p,q))
  by (1). No answer at p or P is purchased here.

In particular the edited experiment gets no credit for extra victims.
Its replay information comes entirely from the original rates. The
mixed lower bound, apart from 3ηn, is the sum of

    1−z−p + w(s(p,q)+z−q).

The term z−q accounts for giving up the insertion search in this
branch. It matters when the original filters are unstable.

## 3. Uniform numerical margin

Under the scalar conditions above,

    1−z−p⁰ + w(s(p⁰,q)+z−q) + b(p⁰q−d) + c p⁰ g ≥ 0.00009.   (2)

[Lean](../../LinearMatroid/BandEdit.lean) checks this pointwise with
rational arithmetic. Here is the main estimate. At z ≥ 1/2 ignore
the nonnegative saving and use z ≤ q. Use g ≥ 1−q−d before
the cap and g ≥ q−1 afterwards. At z ≤ 1/2 with uncapped p⁰,
start from the value at z = q and g = q−d. Put D = q−z.
Multiplying the loss from that substitution by 1−z gives at most

    (2.30072 q − 0.86 − 0.86 D) D

by the posterior inequality. This is nonpositive for q ≤ 0.373.
For larger q complete the square in D and use 1−z ≥ 1/2 to
bound the loss by 3.1(q−0.373)². In the first range substitute
the two saving formulas on either side of p⁰ = a. In the second
range ignore the nonnegative saving. This leaves three quadratics.
The capped low-z case follows from g ≥ −d and z ≤ 1/2.

For fixed q the saving is 1-Lipschitz in p, so replacing p⁰ by p
costs at most 3|p−p⁰| in (2). Sum and use Σ p q ≤ k and the replay
bound. The resulting expected gain is at least

    b(d n−k) + (0.00009−5ζ−6η)n.

With ζ = η = 10⁻⁶ this exceeds b(d n−k) + n/16000. As in
[matched sampling](MATCHED_RATES.md#6-from-a-prior-to-every-input)
apply finite minimax, recording **both** rate vectors at the leaf.
The branch coin and product coins stay outside the game. Use the
actual insertion witness count with the release allowance subtracted
in the first branch and ordinary rejections in the second. Both
payoffs are bounded by O(n), so both vectors can be rounded to a
fine rational grid within the slack by coupling. There is no
requirement to recompute the edit after rounding.

Apply this to Q conditionally and average. The surplus is at least
r/16000. Use the reversed dual of the [two-base reduction](../projections/PARTIAL_STEP.md),
so r ≥ n/4 on the current n-label parent and all certified losers
lift to real decisions. Recurse on paid calls and the residual.
Conditional expected child volume is at most (1−1/64000)n.
Generating the tree with mathematical answers first gives finite
expected total volume, almost sure termination and expected linear
comparisons. The [hidden-cut version](BUCKET_PATCH.md) uses
prediction score 0.41876r and sampling coefficients b d + 1/16000
and b.

Lean checks the local rank charge, Lipschitz bound, posterior penalty,
margin and final slack. The coupling, training and recursion are
written proofs. An [independent check](../../experiments/band_edit.py)
enumerates all masks at the three rate vectors using exact fractions.
