# Estimate one ordinary sum of public scores

[Group counts](GROUP_RISK.md) give an exact direct-sum theorem for estimating several totals with one common set of comparisons.

Give every label x an independent public score aₓ uniform on the
grid {−N,…,N}/N. The N hidden weights have a fixed strict order
with public tie breaks. Let G be the minimum basis and set

    S = Σ_{x in G} aₓ.

The scores have nothing to do with the objective. They are visible
before comparing any weights. Costs and probabilities include the
scores and private coins separately on each fixed order.

**Theorem.** Each of the following is equivalent to exact optimisation
in expected linear comparisons, for arbitrary matroids or within a
class closed under direct sums.

* Estimate S to additive error o(√N) with any fixed positive success
  probability in expected O(N) comparisons.
* Predict just whether S ≥ 0 with error o(1) in expected O(N) comparisons.
* At depth CN, land within w = w(N) ≥ 0 of S with probability
  ω((1+w)/√N). For example, hitting within one with probability
  log(N)/√N suffices.

The last condition can use any one schedule with w = o(√N).
An exact expected linear solver can be truncated at twice its cost
bound to give constant success. Conversely a depth coefficient C in
the last condition gives an exact expected coefficient C. The first
condition at expected cost CN and success p gives C/p, and the sign
condition gives C.

The motivation is estimation. Guessing zero already has mean square
error at most N. Reducing this to o(N) suffices. Even an algorithm
which makes very large errors on nine trials out of ten would suffice
if it hits a narrow enough window on the other trial. This formulation
avoids [modular carries](CARRY_BIT.md) and Fourier analysis.

## What a cheap transcript leaves unresolved

Fix any b-label matroid M with exact worst-order expected minimax
cost Q. Take m copies in public successive weight ranges, N = mb.
Fix 0 ≤ c < Q. As in the [cut argument](CUT_PARITY.md), choose a
full-support distribution π on orders of M under which the cheapest
exact tree has mean cost B > c. Draw the m orders independently.

For a local tree let D be its depth and U indicate that its leaf
allows two different winning bases. Write

    V(t) = max_tree E_π exp(−tD − U).

At t = 0 only exact trees maximise, since π has full support. Trees
can be pruned to a finite set. Hence log V(t) = −Bt + O(t²) near
zero. For any global interleaved algorithm with total cost D and
number of unresolved copies H, the product induction gives

    E exp(−tD − H) ≤ V(t)^m.

Indeed fix scores and coins. A transcript constrains the local
orders separately. At a leaf the penalty factors, and at each
comparison only one local continuation value changes. Averaging
its children and discounting by exp(−t) cannot increase it.
Comparisons between copies have public answers. Consequently for
small enough fixed t > 0 and then small enough η > 0,

    Pr[D ≤ cm and H ≤ ηm] ≤ (exp(tc + η) V(t))^m = exp(−Ω(m)).

This bound on **early** leaves also applies without a depth cap by
stopping the tree at the cap.

With probability 1 − exp(−Ω(m)) at most ηm/2 blocks have two distinct
bases whose scores differ by less than 2δ, for a small fixed δ > 0.
Indeed for each pair expose all scores except one in the symmetric
difference. The bad interval has probability at most 2δ + 1/(2N+1).
Union bound over the fixed finite list of pairs, choose δ small enough
to make the probability below η/4 for large N, and use independent
blocks. This event holds simultaneously for all transcripts.

Thus apart from exponentially small mass, each early leaf has at
least ηm/2 unresolved blocks with a score gap of at least 2δ. At
each such block pick two compatible orders with distinct bases.
Each has posterior mass at least the smallest atom u of π.
Independently in each block sample the posterior by choosing a fair
coin between these two orders with probability 2u and otherwise
sampling the remaining mass. This uses independence conditional on
the leaf, including the public scores and algorithm coins.

Expose these mixture choices and all residual outcomes, leaving the
fair coins hidden. Except with exponentially small probability we
obtain the conditional representation

    S = Z + Σᵢ dᵢ εᵢ,     ℓ ≥ αm,    δ ≤ dᵢ ≤ b,

where α > 0 is fixed, the ℓ signs are independent and fair and Z
is the conditional mean. The paired outcomes are centred at their
midpoint. For late leaves or exceptional leaves we can expose all
remaining orders. In particular E Z² ≤ E S² ≤ N under the whole
experiment. None of these extra exposures is charged to the solver.
They are a way to bound its success even given more information.

## A window bound by clipping a walk

Divide by δ and subtract the guess in the scaled coordinates.
Write X = z + Σ aᵢ εᵢ with aᵢ ≥ 1, W = w/δ, and p = Pr[|X| ≤ W].
Clip X to [−W−1,W+1], obtaining F. Fix every sign except i.
Changing εᵢ from minus to plus raises the clipped value by at least
the number of the two endpoints lying in [−W,W]. With one endpoint
inside there is at least one unit of room, and with both there is
a gap of at least two. Thus E[εᵢ F] ≥ p. Summation and Cauchy–Schwarz
give

    ℓp ≤ E[F Σ εᵢ] ≤ (W+1) √ℓ.

On averaging, for **any** estimator we have

    Pr[D ≤ cm and |guess − S| ≤ w] ≤ O((1+w)/√m) + exp(−Ω(m)).

Constants may depend on M, π and c. This proves the depth claim by
taking c = Cb if Cb < Q. For success p at width o(√N), the expected
cost is at least cm(p−o(1)). Let c tend to Q. Conversely on the
repeated instance, with probability p solve all copies exactly,
and otherwise make no comparisons. **The limiting optimal expected
cost per copy for success p is pQ.** This equality concerns worst
orders with the stated public separation between copies.

## Why the sign also works

Suppose the expected cost is at most Cm on the copies with C < Q.
Pick C < c < Q. Early leaves have probability at least 1−C/c.
By the second moment bound take a fixed K large enough that a
positive constant mass remains early with |Z| ≤ K√m and ℓ ≥ αm.

Partition the fair signs into L groups of nearly equal sizes for
a sufficiently large fixed L. In each group the sum T has variance
v ≥ δ²αm/(2L) for large m and fourth moment at most 3v² by expansion.
Cauchy–Schwarz applied to T² on {T² ≥ v/2} gives probability at
least 1/12 for that event. By symmetry each direction has probability
at least 1/24. Choose L so that L√(δ²α/(4L)) > K. With probability
at least 24^(−L) all groups simultaneously push above the offset,
and with the same lower bound all push below it. Either sign guess
therefore incurs a fixed positive error. This contradicts o(1)
error and proves the expected coefficient claim after converting
from comparisons per copy to comparisons per label.

## A concrete estimation problem

For each fixed weight order let g be its vector of winner bits.
An estimator of the form a · h with h independent of a has mean
square error E[a₁²] E[‖g−h‖²]. For binary h this charges every
wrong membership. A potentially different strategy is to choose
comparisons **after seeing the scores**, trying to leave ambiguity
only between similarly scored labels. At a transcript with exchange
components C the winner count in each C is fixed. Thus the public
component mean estimates incur absolute error at most

    Σ_C min(r_C, |C|−r_C) (max_C a − min_C a),

where r_C is the component winner count. This follows by summing
deviations from the mean over winners or over losers. This worst-case
bound can be wasteful. In particular with a known prior the actual
optimal mean square loss is aᵀ Cov(g | transcript, a) a averaged
over transcripts and scores. A linear comparison strategy making
that average o(N) uniformly over priors would suffice by finite
minimax (use the finite set of possible target scores and round
estimates to the nearest grid point). We do not have such a strategy.

[Lean](../../LinearMatroid/ScoreWindow.lean) verifies the signed-walk
window estimate for rational steps, with √(ℓ+1) in the numerator
in place of √ℓ. It proves the upper bound by induction on the walk,
tracking both the mean and covariance. The [product lemma](../../LinearMatroid/ShuffleGame.lean)
covers the interleaving algebra for rational discounts. The probabilistic
reduction and the sign argument are written proofs.
