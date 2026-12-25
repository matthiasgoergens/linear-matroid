# Independent weights give useful comparisons

**Update.** [One fixed batch](PRODUCT_GRID.md) now predicts all but an arbitrarily small fraction of the bits, even with a small number of adversarial moves.

Fix any matroid. Draw independent atomless weights W_i, with a
possibly different known distribution for each label. Minimise and
write Y_i for greedy membership. Set V = Σ Var(Y_i), n > 0.

**Theorem.** If V ≥ αn for 0 < α ≤ 1/4, a fixed list of at most n
ordinary label comparisons has expected [posterior gain](POSTERIOR.md)
at least α⁶ n / 2²². Even one comparison can give gain at least
α⁶ / 2²². Numeric quantiles are used to choose IDs in advance.
The algorithm never compares a weight to a number.

This rules out independent nonidentical keys as a hard prior for
the one-step question. Independence is lost on conditioning, so it
does not justify iterating the bound to exact optimisation.

## Who controls membership?

Remove i and sweep all other labels from light to heavy. Write T_i
for the weight that first spans i, using minus infinity for loops
and plus infinity for coloops. Then Y_i = [W_i < T_i]. Put

    p_i = F_i(T_i),    v_i = E[p_i(1−p_i)],

where F_i is the CDF of W_i. We have V ≤ 2 Σ v_i. Indeed resampling
W_i changes at most two membership bits, and changes any only if i
flips. Conditional on including i, the rest is the optimum of the
contraction, contained in the deletion optimum by greedy (spanning
only gets easier with i present). The flip probability is 2v_i.
Sum Efron–Stein over the bits, charging half the expected number of
changed bits to each resampling.

## A comparison that sees the threshold

Let X = [W_i < W_j] for j distinct from i and s = F_i(W_j). Then

    Cov(Y_i,X) ≥ v_i E[s(1−s)].

Condition first on W_i. The conditional covariance is nonnegative
because moving j later can only help i, and X also increases.
For the covariance of the two conditional means, draw T_i and a
fresh W'_j independently, both independent of W_i. This gives the
same two conditional means. Their covariance is the average of

    min(p,s') − p s' ≥ p(1−p) s'(1−s')

for p = F_i(T_i) and s' = F_i(W'_j), proving the claim. The fresh
copy matters since the actual threshold can depend on j.

## Why diffuse visitors cannot hide all the thresholds

Take δ = α/16. Write J_i for the interval between quantiles δ and
1−δ, and I_i for the smaller interval from 2δ to 1−2δ. Use left
quantiles throughout. Call i private if every other label has
probability less than δ/2 of landing in J_i.

The private I_i are disjoint. If two intersect, take the one whose
outer interval starts later. Its left strip from quantile δ to 2δ
is contained in the other's outer interval, contradicting privacy.

Here is the matroid step. For every i ≠ j,

    (1−4δ) Pr[T_i = W_j ∈ I_i]
        ≤ Pr[W_j ∈ I_i] Pr[T_j ∈ I_i].

Indeed, if j first spans i, contract the set A of other labels
strictly earlier than j, excluding i. Then i and j are parallel
nonloops. In particular A does not span j but A plus i does. If
W_i also lies in I_i, the labels before the interval cannot span
j, and those through its end excluding j do span j. Hence T_j lies
in I_i. On the left W_i is independent of the pivot event. On the
right W_j is independent of T_j. This switch of independence is
why we can add the bounds even with many possible visitors.

Sum over private i and all j. For fixed j the probabilities of
T_j falling in the disjoint intervals sum to at most one. Outside
I_i the conditional variance p_i(1−p_i) is at most 2δ. Therefore

    Σ_private v_i ≤ 2δ n + δ n / (2(1−4δ)) ≤ 3δ n.

## Spend the comparisons together

The remaining labels contribute at least αn/4 to Σ v_i. For each
pick one witness j with probability at least δ/2 in J_i. Then
E[s(1−s)] ≥ δ²/4. Compare these pairs, reusing repeated answers.
For each such i the gain in its own bit is at least

    Cov(Y_i,X)² / Var(X) ≥ δ⁴ v_i² / 4

when X is nonconstant, with the zero case immediate. Observing the
whole list can only increase expected gain in each bit. Summing and
using Cauchy gives δ⁴ α² n / 64 as claimed. The largest individual
bit bound gives the single-comparison statement as well.

This is a written proof. The next issue is to replace independence
in the pivot switch and the conditional covariance argument. The
[affine example](AFFINE_ORDER.md) precludes a universal extension
of the single-comparison conclusion.
