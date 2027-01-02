# Use the certificate again inside the sample

[Two matched experiments](TWO_SLOPES.md) reduce sufficient retention to 70.45% without a new stability hypothesis.

[Steeper rates](STEEP_RATES.md) give a conditional 69.5% calculation. The [binary cube](RATE_CUBE.md) defeats a proposed uniform stability argument. The threshold here uses no such assumption.

**70.5% retention suffices on two bases**, improving the
[70.938% bound](BAND_EDIT.md). The useful change is that the
certificate can help pay for an exact sample answer. Previously
we used its predictive accuracy and paid for the whole sample.

Minimise in a strict order. Count weight comparisons only. Suppose
that on every input partitioned into two supplied bases of size r,
in expected O(r) comparisons we can produce r labels X and a
matroid Q on X such that

* every greedy loser of Q loses globally on every run,
* E rank(Q) ≤ d r on every order, with d = 0.295.

**Then every matroid admits exact Las Vegas optimisation in
expected linear comparisons.** The hypothesis is open. It suffices
to retain a set I from the other half, of expected size at least
0.705 r, whose members all win on restriction to X ∪ I. Contract I
in that restriction to get Q. Its rejections persist on restoring
the deleted elements.

## 1. What gets charged

A certificate routine on n labels of rank k may request exact
solutions to other matroids. Its gain is the number of certified
losers returned, less the sum of the sizes of all exact requests.
We aim for expected gain

    b(d n − k) + 0.0005 n,       b = 1.86.                     (1)

A negative lower bound is intentional. We average over Q only at
the end. All local comparisons outside the exact requests must have
expected cost O(n).

Draw a product sample S, of size m. Given its exact solution,
[bounded insertions](DEEP_VICTIMS.md#1-a-pointwise-filter-theorem)
certify global losers. We will reduce the m-label bill as follows.

1. Obtain a pool of labels of S with an auxiliary matroid whose
   losers **win in S**.
2. Sometimes run the certificate routine recursively on this pool.
   Contract the resulting winners in S and request an exact solution
   on the remainder. Otherwise request the entire sample.
3. Reassemble the exact answer on S before looking for global losers.

A sample winner may lose globally. It contributes only a unit saved
on the internal sample bill. All exact requests made to obtain
those savings are charged. The nested routine has a fixed depth
limit, distinct from the outer recursion that answers exact requests.

## 2. Getting the pool and pricing the saving

Set ε = 10⁻⁸. Apply [shared padding](../structure/SHARED_PADDING.md#the-construction)
to the sample restriction with T ≥ 4/ε packets, each consisting of
the restriction and its reversed dual, in separate contiguous price
intervals. There are 8m padding labels. The two supplied bases have
size (T+4)m. Ignore the empty sample. Run the hypothesis once, with
a fixed linear comparison cap large enough that overflow probability
is at most ε by Markov. On overflow use empty pools.

Split the returned auxiliary matroid along the intervals. For each
interval contract all earlier **pool** labels and restrict to the
pool labels in the interval. This preserves every greedy decision
there, and ranks telescope. The padded greedy answer on each real
interval is exactly the corresponding copy's answer. Thus a local
pool loser loses in S on a primal copy and wins in S on a dual copy.

Let x,y be total primal and dual pool sizes divided by T, and U,V
the corresponding rank sums divided by T. Dropping at most 8m
padding labels gives

    E(x+y) ≥ (1−2ε)m,        E(U+V) ≤ d(1+ε)m.                (2)

These bounds hold for each given sample and order. Select a uniform
dual copy. With probability λ/b run the nested routine on its pool,
where λ = 1.148. If the child guarantee is b(d n − k) − L n,
the expected net saving on the sample bill is at least

    λ E(d y − V) − (λ/b)L n.                                  (3)

Indeed the residual sample size is m minus the number of child
certificates. Use fresh child randomness given the selected pool.
We now lower bound the first term in (3) without any assumption
on the overlap between the two orientations.

## 3. Learning before the draw

Work under an arbitrary prior on orders. Use the preparation in
[matched rates](MATCHED_RATES.md#2-choosing-the-rates-before-the-final-sample)
with multiplier t = 1.16. Let H be its final history and p the
rates in [a,1−a] for a small fixed a > 0. Let Kᵢ be the bit that i
raises rank over its cheaper sampled predecessors. Write

    Yᵢ = Pr(Kᵢ = 1 | H,S),     qᵢ = E_S Yᵢ,
    pᵢ⁰ = min(1,t qᵢ),          Σ pᵢ qᵢ = E_S rank(S) ≤ k.

The bit and Yᵢ ignore i's own coin. Let Yᵢ' be the updated posterior
after the capped pool experiment, including coins and outputs.
We can ensure

    E Σ |pᵢ−pᵢ⁰| ≤ ε n,      E Σ_{i in S} |Yᵢ'−Yᵢ| ≤ ε n.       (4)

For the second inequality use [decision replay](TILT_PAIR.md#2-replay-for-decisions-including-absolute-error)
at the frozen rates in place of replaying a predictor. Its squared
movement bound implies the absolute bound by Cauchy–Schwarz. Run
with half the error allowance and cap training at linear depth,
keeping the full history on completed branches. Overflow contributes
at most n times its probability. Include this cap in the backwards
budgets for stabilising the rate evaluations. This uses no nested
certificate comparisons in training.

## 4. A price for overlap

For i in S let Aᵢ,Bᵢ be the fractions of primal and dual copies
including i in their pools. Conditional on everything observed,
every included sample winner must win in its primal pool, and
every included sample loser must win in its dual pool. Hence

    U ≥ Σ Aᵢ Yᵢ',             V ≥ Σ Bᵢ (1−Yᵢ').

Take c = 2.2, e = c−λ = 1.052, h = λd. Add c(U+V−dm) to
λ(d y−V). By (2) this increases the expectation by at most cdεn.
Both rank coefficients are now positive. Substitute the lower
bounds and use (4), losing at most (c+e)εn more. The expression
to lower bound in expectation is now

    Σ_{i in S} [Aᵢ cYᵢ + Bᵢ (e(1−Yᵢ)+h) − cd].

Put F(v) = min(cv,e(1−v)+h) and u = (e+h)/(c+e). The two lines
meet at height cu. For any A,B in [0,1],

    A cv + B (e(1−v)+h) ≥ F(v) + cu(A+B−1).                    (5)

Subtract cu from each line. One remainder is nonpositive, the other
nonnegative. Taking the whole negative remainder is the worst case.
Summing (5), using (2) and averaging over each label's own coin gives

    λ E(d y−V) ≥ E Σ pᵢ (E_S F(Yᵢ) − cd) − 7εn.               (6)

Only one random dual pool ever needs processing. The primal copies
are useful because they constrain the ranks available to dual copies.

## 5. Paying for the certificate

Condition on H and drop subscripts. For a fixed order let f be the
probability of K over sample coins. Put z = E[f 1{f ≥ 1−ε}] over
the posterior orders. Then 0 ≤ z ≤ q and E_S (z−Y)₊ ≤ ε.
Indeed the part of Y from those near-certain orders has mean z
and never exceeds their mass, which is at most z+ε.

Set g = E_S F(Y) + 2cε. We have

    z ≥ u   implies   g ≥ e(1−q)+h,
    z ≤ u   implies   (1−z)(g−h) ≥ (cz−h)(1−q).

In the first case use the descending line. In the second use the
chord from (z,cz) to (1,h). Each line is below F on [z,1] and
has slope between −e and c. Below z the shortfall is at most
2c(z−Y)₊. The numerical inequality for p⁰ = min(1,tq) is

    1−z−p⁰ + b(p⁰q−d) + p⁰(g−cd) ≥ 0.0007.                   (7)

For intuition, in the low case with p⁰ = tq, substituting z=q
and g=cq gives a quadratic with minimum above 0.0009 near 0.309.
With D=q−z the actual loss from this substitution satisfies

    (1−z) loss ≤ ((1+t(c−h))q−1−D)D.

It is nonpositive up to q=0.315. Above that point completing the
square and using z ≤ u < 0.43 bounds it by 4.4(q−0.315)², less
than the growth of the quadratic. The high case gives a different
quadratic. Both capped cases follow by linear bounds.
[Lean](../../LinearMatroid/PoolFeedback.lean) checks (5), the loss
bound, (7), the depth and final contraction over rationals. The same continuous inequalities
extend to real probabilities by density, taking the minimum
admissible g on each closed region. The probabilistic reductions
and recursion here are written proofs.

By bounded insertions with tolerance ε, the expected number of
certificates minus extra exact requests is at least
E Σ(1−zᵢ) − 3εn. Subtract m and add the first term of (3).
By (6) and (7) this gives at least

    b(d n − k) + (0.0007 − 20ε)n.                             (8)

Here changing p⁰ to p costs at most 4εn by (4), replacing g by
E_S F costs at most 2cεn, and the other losses are 7εn and 3εn.
Use Σ pᵢ qᵢ ≤ k after changing rates in the scalar expression.

## 6. Removing the prior and closing both recursions

For the finite minimax game score the number of labels with bounded
insertion witnesses (including sample rejections), minus εn for
the release allowance, minus m, plus λ(d y−V). This score is
independent of the nested routine. Fix the insertion bound for
rates in [a/2,1−a/2] and the capped pool experiment in advance.
Average over the fresh sample and experiment outside the game.
The score is bounded in absolute value by 5n. Round the prepared
rates to a sufficiently fine finite grid inside those bounds.
Coupling the coins makes the probability of any changed bit at
most the sum of rounding errors. Thus we can keep 0.0006 in (8).
The capped preparation trees with grid outputs form a finite game.
Minimax gives one mixture attaining this guarantee on every order.

At nesting depth zero return nothing and pay nothing, so L₀ = bd
suffices. At depth j+1 apply the mixture and (3) to get expected gain

    ≥ b(d n − k) + (0.0006 − (λ/b)Lⱼ)n.

We can use Lⱼ₊₁ = (λ/b)Lⱼ. Since λ/b < 1, depth 20
gives (1). All nested inputs have size at most n. Expected local
work in comparisons and expected total exact request size are O(n).

Finally use the [two-base step](../projections/PARTIAL_STEP.md#choosing-a-direction-without-comparisons)
on a parent of size N, reversing and dualising its padded instance
so local losers are real decisions. Its half-size r is at least N/4.
Build Q and apply (1) conditionally on Q. Averaging cancels the
rank charge. The expected number of real decisions minus all exact
request sizes is at least 0.0005 r. Recurse on those requests and
the residual after applying the decisions. Expected total child
size is at most (1−1/8000)N. Generate the recursion tree first
using mathematical answers to the requests. Summing expected
volumes gives almost sure termination and expected O(N) comparisons.
