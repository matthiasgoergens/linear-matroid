# Clusters of possible answers and a test for rare successes

[Shared checks](SHARED_CHECKS.md) extend the test to long lists with a double logarithmic cost and give a second exact cluster bound.

Use strict orders on n ≥ 2 labels. Let G be the minimum basis and
e(A,B) = |A−B| the exchange distance between bases. Hamming distance
between their masks is 2e. Only weight comparisons cost anything.

## Exact recovery using the mass near the answer

Give the algorithm any public probability distribution μ on bases.
Write B(A,k) for the closed exchange ball and use the
[anchor tournament](ANCHOR_BALLOT.md) parameters H = 1+log* n,
F = ceil(H log₂(2H)), P = F ceil(log₂(2F)). There is one Las Vegas
algorithm with expected cost on each input at most

    O(n + min_k (k+1) (1/μ(B(G,k)) + P)).                     (1)

Ignore zero masses. The algorithm knows neither the best radius nor
the mass near G. As with the tournament we may condition on an
earlier transcript and exclude its cost.

For example μ may be uniform on all bases one exchange from G, with
Θ(n²) distinct possibilities and no mass on G. The bound is linear.
The same conclusion holds for mass Ω(1/P) within O(n/P) exchanges,
even if spread over exponentially many bases. Finding such a μ on
every input remains open.

**Packing step.** Given any family of balls, scan it in decreasing
radius and keep a ball iff disjoint from all those already kept.
For every original ball of radius k there is a kept ball of radius
j ≥ k meeting it, possibly itself. Every point in the original ball
is within 2k+j ≤ 3j of that kept centre. For the original centre
alone the bound is k+j ≤ 2j. Processing the small radii first would
lose this guarantee relative to the kept ball's own radius.

Try budgets T = n, 2n, 4n, … . Form all balls B(A,j) satisfying

    j+1 ≤ T μ(B(A,j)),       P(j+1) ≤ T.

This search uses no comparisons. Pack them as above. By disjointness
Σ(j+1) ≤ T over kept balls. Use their centres with allowances 2j
in the grouped tournament, skipping empty lists. Its cost is O(T).
Once T reaches the minimum in (1), a ball centred at G qualifies.
So some kept entry meets its allowance. With probability at least
0.95 the tournament returns a basis at distance O(T/P) from G.
This needs protection of just one entry on the fixed input.

As in [exact recovery](ANCHOR_BALLOT.md), give fresh
[repair](../repair/ROOT_REPAIR.md) a sufficiently large constant
times T comparisons. Stop only on completion. Conditional on a good
prediction the mean repair cost is O(n+T), so each qualifying attempt
times out with probability below 1/4 including tournament failures.
Doubling thus costs O(n plus the first qualifying budget) in expectation.

## A quantitative obstruction for arbitrary predictors

On the [local record prior](LOCAL_RECORD.md), let a be the price per
comparison, d = 0.1735. For **any** adaptive prediction Z of the whole
mask at expected cost C, writing D for Hamming distance,

    Pr[D(Z,G) ≤ n/10] ≤ 2a(C/n + 228)/(d − 1/6).              (2)

In particular a linear budget buys success probability O(a), even
if the predictor is arbitrarily bad on failures. This replaces an
asymptotic vanishing bound by a rate. The constant is loose.

The only prior property needed is that an experiment spending c
comparisons in expectation may submit a mask Y or abstain, with

    E[1_submit (dn − D(Y,G))] ≤ ac.

This follows from (3) of the local record note by keeping the whole
original problem on abstention and removing all labels on submission.
The experiment may know the prior. In particular it may compute
conditional probabilities by free enumeration.

**Test.** After producing Z, start with 32 credits. Use these rules
in order, with at most n checks.

1. At nonpositive credit abstain.
2. At the limit sort the input, compute G and submit G.
3. If conditional mean D(Z,G)/n is at most 1/6, submit Z.
4. Otherwise check one uniformly random label, independently with
   replacement. Gain one credit for agreement and lose seven for
   disagreement. Repeat.

The history for rule 3 can consist of the proposal transcript and
the sequence of agreement bits alone. Check a label by comparing it
with all others and testing whether adding it to its cheaper set raises
rank. Ignore the other information revealed by those comparisons.
Submit Z on null histories. Each submission earns at least
(d − 1/6)n in conditional expectation.

**Cost under the prior.** Each check has conditional mean increment
at most 1−8/6 = −1/3. Terminal credit is at least −6. Summing expected
increments gives at most 114 expected checks. Sorting costs at most
n² comparisons and occurs with probability at most 114/n. Including
the checks this costs at most 228n extra comparisons in expectation.

**Power on each good input.** Fix the order and proposal transcript
with D(Z,G) ≤ n/10. At each live history the next disagreement
probability is at most 1/10. For t = 31/32 we have

    (9/10)t + (1/10)t^(−7) ≤ (9/10)t + (1/10)(5/4) < 1.

Hence t raised to current credit has nonincreasing expectation when
stopped, simply by induction on the bounded number of checks. On
abstention its value is at least one, so abstention probability is
at most t^32 < 1/2. Combining the two laws gives (2). The test may
take many steps precisely on those rare good inputs.

Any fixed error fraction γ < d works with changed constants. Choose
γ < u/(u+v) < b < d with positive integer gains u and losses v.
Use threshold b. Prior drift is bounded strictly below zero, and
(1−γ)t^u + γt^(−v) has positive derivative at 1. Take t just below
one and enough initial credit to make the initial potential below 1/2.

## What the hard prior must avoid

After C expected comparisons propose any family of balls, each with
j+1 ≤ n/100000. Let W be the maximum sum of j+1 over disjoint
subfamilies. Then

    Pr[G lies in the union] = O(a (1 + (C + E W)/n)).         (3)

Pack as above and use allowances 3j. The returned basis has Hamming
error at most 2·125·8·3(j+1) ≤ n/10 with probability at least 0.95
on covered inputs, by the grouped tournament. Use any fallback for
an empty list. Apply (2). This needs no independence between family
and input. It improves the [earlier list criterion](RECORD_RATE.md)
and can tolerate arbitrarily many overlapping balls.

For example, even if μ is chosen adaptively, the probability that
**some** j+1 ≤ n/100000 satisfies μ(B(G,j)) ≥ (j+1)/T is
O(a (1+(C+T)/n)). Take all qualifying balls, whose W is at most T.
There is no union bound over scales.

Separately, [fractional probes](FRACTIONAL_PROBES.md) give a different
regime. For any fixed K, lists of L bases with k + ln L ≤ K n/log₂(2n)
have hit probability O_K(a (1+C/n)) at exchange radius k. Indeed the
deterministic reduction yields Hamming error at most n/10 whenever
the list hits, in O_K(n) extra comparisons. Arbitrary mask centres
can first be projected to nearest bases, at most doubling Hamming
error by the triangle inequality.

## Formal scope

[Lean](../../LinearMatroid/ClusterTest.lean) proves disjoint packing
and domination for sorted finite families, and the two bounds on
finite binary test trees with rational transition probabilities.
The risk allowance starts at t^32 and is multiplied by t or 5/4,
so it dominates t raised to credit at every node. The conversion
from the comparison experiment to these hypotheses, the prior
argument and the expected optimisation bounds are on paper.
