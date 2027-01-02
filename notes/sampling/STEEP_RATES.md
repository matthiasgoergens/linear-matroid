# Can one order fit a stream of random requests?

[Two matched experiments](TWO_SLOPES.md) avoid the extra stability assumption at 70.45% by charging forecast reversals against rank.

[Matched switches](MATCHED_CUBE.md) show that §5 needs its freedom to choose the points or preliminary learning. Arbitrary matched points can be unstable for arbitrarily many rounds.

The [nested certificate theorem](POOL_FEEDBACK.md) needs 70.5%
retention on two bases. **69.5% would suffice if the following
game has sublinear score in the number of rounds**, uniformly in
the size of the matroid. The [binary cube construction](RATE_CUBE.md) disproves this
game bound. The narrower criterion below survives. The point
of the game is to locate what is lost by ignoring the rate rule.

## A game on a single matroid

Fix a matroid M on n labels. In each of T rounds announce a subset
S and a sign ±1 for each member. Then flip one independent fair
coin σ in {−1,1}. Future announcements may depend on all earlier
flips. After seeing the entire path choose **one** strict order π.
In each round take the greedy basis of the announced restriction
in that same order and score

    σ times the sum of the announced signs on that basis.

Let R(T) be the supremum of expected total score divided by nT over
all nonempty matroids, sizes and announcement trees. Computation is
free. The last player maximises the total, with no obligation to use
an order predictable before the flips.

**Dichotomy.** Suppose the two-base pool hypothesis of
[the nested certificate theorem](POOL_FEEDBACK.md) holds with
d = 0.305. If the general expected linear comparison bound fails,
then R(T) ≥ 10⁻⁶ for **every** positive T. In fact the witnessing
matroid can be chosen so the bound holds with product draws of S
at rates between 0.22 and 1, with the signs chosen before the draw.
The tree of rate vectors and signs need only depend on past flips.
No minor changes, contractions or changes of objective are allowed
between rounds. The constant is conservative.

One reason the distinction matters is that arbitrary matroid
requests win easily. For n = 2^T start with one block, pair its
members arbitrarily and ask for one winner in each pair, assigning
opposite signs. After the flip put the desired winners in the
first half of the block and the rest in the second. Repeat within
each block. The final order satisfies every request for score nT/2.
This construction changes the pair matroid with the flips. It does
not give the claimed obstruction on a single matroid.

Even adaptive play with at most K distinct sets on each path has
expected score at most n√(KT). Number the sets in order of first use.
For each slot and label accumulate its signed coin sum, zero when
absent. Each increment has conditional mean zero, so the sum of
expected squares is at most nT. The hindsight basis choices score
at most the sum of absolute values of these nK accumulators.
Apply Cauchy–Schwarz. Thus the game genuinely requires many different
restrictions. One cannot just change the signs on the same probes.

## 1. A bound for adaptive learning

For a fixed order π and product rates p write fᵢ(π,p) for the
probability that i raises rank over its cheaper sampled predecessors.
It ignores its own coin. Thus for G the greedy basis on the sample,

    pᵢ fᵢ(π,p) = E 1{i in G}.

Start with any random order. Before round j use the history to
choose any vector pⱼ in [a,1]ⁿ with a = 0.22. Observe any additional
information, giving the next history. Write qⱼ and qⱼ' for the
posterior means of f(π,pⱼ) before and after this observation,
**both at the old rates**. Then

    E Σⱼ ‖qⱼ'−qⱼ‖₁ ≤ (2/a) nT R(T).                          (1)

The observations may include private randomness and even exact
answers. Only their conditional laws matter. Finite trees suffice
for the application.

**Proof.** Write vⱼ for the vector of signs of the posterior changes,
breaking zeros arbitrarily. By conditioning before and after,

    E ‖qⱼ'−qⱼ‖₁ = E ⟨vⱼ−E_before vⱼ, f(π,pⱼ)⟩.

At each step draw a second observation independently from its
conditional law given the current past, with sign vector wⱼ.
Use only the real observation in the history. Replacing E_before vⱼ
by wⱼ leaves the expectation unchanged. Move the choice of π outside
the sum as a hindsight maximum for an upper bound.

Now generate two independent possible observations at each node,
using the conditional law at that node. A fresh fair coin chooses
which is real and which is the second draw. Continue down the real
branch. This produces the same joint law of histories and second
draws. The difference vⱼ−wⱼ is σⱼ times a vector Dⱼ fixed before
the flip, with entries in [−2,2]. Pre-generate the entire tree.

At each node draw the restriction at pⱼ. Independently assign signs
with means a Dⱼᵢ/(2pⱼᵢ). For each fixed order the expected signed
basis sum before multiplying by the flip is (a/2)⟨Dⱼ,f(π,pⱼ)⟩.
Moving the maximum inside these extra draws only increases its
expectation. This proves (1). The signs may be fixed by averaging
while keeping the random restrictions, or both can be fixed.
In particular a lower bound obtained from (1) holds already for
the product version described above.

## 2. Seven safe rates

Use the notation of [pool feedback §§3–5](POOL_FEEDBACK.md#3-learning-before-the-draw),
changing the constants to

    d = 0.305,    b = 1.9,    c = 2.5,    λ = 1.5,    e = c−λ = 1,
    h = λd,       u = (1+h)/(c+1),        ε = 10⁻⁸.

The following pairs of rates and survival ranges are safe.

| Rate p | Lower q | Upper q |
| ---: | ---: | ---: |
| .22 | 0 | .436 |
| .45 | .425 | .470 |
| .55 | .466 | .493 |
| .625 | .490 | .518 |
| .70 | .512 | .550 |
| .80 | .540 | .610 |
| 1 | .580 | 1 |

More precisely, let 0 ≤ z ≤ q ≤ 1 and suppose either

    g ≥ 1−q+h,    or    z ≤ u and (1−z)(g−h) ≥ (cz−h)(1−q).

Then on each indicated interval

    1−z−p + b(pq−d) + p(g−cd) ≥ 0.002.                         (2)

In the first case take z=q and the upper endpoint of q. In the
second substitute the lower bound on g. The expression is increasing
in q at fixed z since (cz−h)/(1−z) ≤ 1 < b. In the first row take
q=z. In every other row take the lower endpoint of q even if below z.
Multiplying by 1−z gives a quadratic in z with positive minimum.
[Lean](../../LinearMatroid/SteepRates.lean) verifies the seven rational
inequalities and linear interpolation. The bounds extend by continuity
at the minimum allowed g in either region.

Define P(q) by linear interpolation across each overlap, using the
listed constant elsewhere. Inequality (2) holds at P(q) by affinity.
Unlike the [earlier squeeze](MATCHED_RATES.md#2-choosing-the-rates-before-the-final-sample),
P(q)/q can increase. This is why the usual iteration argument
does not justify using these rates after learning.

## 3. A fixed point before learning

Suppose R(T) < 10⁻⁶ for some fixed T, or just that the product
version has this bound. Under any prior run T rounds. At each
current history find a fixed point

    p = min(1−ε, P(q(p)))

coordinatewise, where q(p) is the **current** posterior mean of
f(π,p). Existence follows by Brouwer since the coin expectations
are polynomials and P is continuous. Unweighted work is free.
Use [decision replay](TILT_PAIR.md#2-replay-for-decisions-including-absolute-error)
at these rates to train against the capped pool experiment, exactly
as in pool feedback. This training constitutes the new observation
in (1). It has a fixed linear depth cap, allowing εn expected
absolute movement on included labels in the subsequent experiment.
There is no need to preserve the fixed point through training.

Stop at a uniform round after its training and draw a fresh sample
at that round's original rates. This costs O(Tn) comparisons for
fixed tolerances. By (1) the expected total absolute change from
q to q' in this round is at most 10⁻⁵ n. The same statement holds
if the training sequence is generated in full only for analysis.

To apply (2) use the **new** posterior for z,g,q', where
g = E_S min(cY,1−Y+h) + 2cε. The chord argument gives exactly
the disjunction above at q'. We do not need P to be Lipschitz.
If Δ = |q−q'|, use z₀ = min(z,q) and g₀ = g + cΔ in (2) at
the old q. For the first branch this follows from c ≥ 1.
For the second the chord value h+(cz−h)(1−q)/(1−z) increases
with z and has absolute slope at most 1 in q for z ≤ u.
Thus moving back to the new posterior loses at most
(1+b+c)Δ. Capping the rate costs at most 5ε more per label.

## 4. Accounting

Repeat [the two recursions](POOL_FEEDBACK.md#6-removing-the-prior-and-closing-both-recursions)
with these constants. For clarity, the expected gain before the
nested depth loss is at least the sum of

    1−z−p + p(g−cd)

up to 20εn. The bounded insertion bill costs 3εn. In the pool
calculation adding the rank charge, replacing the posterior and
paying for missing copies cost at most (cd+c+e+2cu)εn ≤ 7εn.
The chord allowance costs 2cεn. Use Σ p q' ≤ k for the n-label
rank-k routine. By (2) and the movement estimate the result exceeds

    b(d n−k) + 0.0018 n.

As before use a fine finite grid of rates, allowing [a/2,1−ε/2]
for bounded insertions. Only the final sampling rates are rounded.
Couple the draws, keeping the same capped pool routine given S,
and retain 0.0016 n slack after finite minimax. No oracle for
choosing a real fixed point is needed by the resulting comparison
tree. At nesting depth j the inherited loss is at most
bd(λ/b)^j n. Choose a fixed j making this below 0.0006 n.
This leaves 0.001 n surplus on average when applied to the
two-base pool. The outer expected child volume is at most
(1−1/4000) times the parent size. This proves the dichotomy.

## 5. What remains after the counterexample

The game reduction is too strong. The proof needs only the following
condition. For some fixed T and C, on every prior one can first
make Cn comparisons, then choose fixed points and capped replay
preparations as in §3 for T rounds with

    E Σⱼ ‖qⱼ'−qⱼ‖₁ ≤ 10⁻⁵ nT.

The replay caps must be uniform linear bounds and give the stated
movement guarantee for the subsequent pool experiment. Initial
learning is harmless since the prior in §3 was arbitrary. Thus if
the 69.5% hypothesis holds but general linear comparisons fail,
for every T and C there must be instances resisting even this
preparation, with movement at **matched** rates. This follows by
the same minimax argument, using the displayed inequality directly
instead of (1). The [cube](RATE_CUBE.md) fails both requirements
for such an obstruction.

The learning argument and recursions are written proofs. The game
counterexample gives no lower bound for matroid optimisation.
