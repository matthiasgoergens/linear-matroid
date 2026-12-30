# Screening splits by peeling short circuits

[Leaving one label for a comparison](LAST_LABEL.md) improves the menu penalty by a logarithmic factor when some proposal is tight.

A long fundamental circuit can be a poor guide to the cost of a
[sample test](SPLIT_SAMPLE.md). We can choose a different order
just for the proof, even one that depends on the hidden optimum.
The same structural parameter pays for solving the chosen split.

For a matroid N write ν(H) = |H| − r_N(H), and put

    t_b(N) = max {ν(H) : H contains no circuit of size ≤ b}.

This is computable without prices. A large value witnesses a concrete
obstruction, a restriction with large girth and large nullity.
The maximum includes the empty set.

## One thinning step

For a fixed H of nullity d, retain labels independently with
probability p. Then, writing t = t_b(N),

    ν(H ∩ S) ≥st Binomial((d−t)₊, p^b).                        (1)

While H contains a circuit of size at most b, record that circuit
and remove **any** one of its members as pivot. Each removal reduces
nullity by one. We therefore record at least d−t circuits.

For every T ⊆ H the number of recorded circuits contained in T
is at most ν(T). Indeed visit T in reverse removal order, starting
with the unremoved labels. Each intact circuit forces its pivot to
be rejected because its other members are already present. Apply
the [shared witness inequality](PRIVATE_COINS.md) to nullity,
whose increments are zero or one. This proves (1). Any specific
peeling sequence works and its actual circuit lengths give individual
success probabilities. No order on the sampled labels is used in (1).

## Why this measures the right thing

Fix X and Y = E − X and use the two local matroids

    R = M/X on Y,      L = (M|X)* on X.

Let G be the true cheapest basis and d = r(X) − |G ∩ X|. Then
H = G ∩ Y has nullity exactly d in R. Indeed G ∪ X spans M.
After deleting unsampled Y, all sampled members of H still win.
If j is the new deficit, the new outside winners have nullity j
in R by the same identity. Hence j ≥ ν_R(H ∩ S).

Condition on this entire first sample. In the resulting matroid
take the complement of its optimum and reverse prices. This is
dual greedy, with the retained Y first in the proposed split.
The dual deficit is j by the dual rank formula. Its outside matroid
is L, unchanged by the first deletion. Deleting unsampled X in the
dual implements exactly the prescribed contractions. Thus (1) applies
again with fresh coins. The score z is computed exactly as before
by sorting the one sample and testing the split in the sampled minor.

Write u = t_c(R), v = t_a(L), s = p^c and w = p^a. We have

    d ≥ z pointwise,     z ≥st Z,
    J ~ Binomial((d−u)₊, s),     Z | J ~ Binomial((J−v)₊, w).   (2)

The second kernel is increasing in J. We may also interchange the
two sides, since the deletions and contractions commute. Both bounds
hold for the **same** observed score. The earlier fundamental
certificate estimate can be stronger when it has few exceptions.

## Choosing a split and solving it

For a menu of m proposals with uniform u,v bounds, choose minimum z.
With q = sw,

    E d(chosen) ≤ u + 2v/s + 2(ln m + (ln 2) min d)/q.          (3)

Indeed (2) gives

    E 2^(−z) ≤ (1−w/2)^(−v) (1−q/2)^((d−u)₊)
             ≤ exp(wv − q(d−u)/2).

Sum the normalised exponential bounds over the menu, keep the chosen
term, use z(chosen) ≤ min d and apply Jensen. As in the
[weighted version](PRIVATE_COINS.md#screening-and-exact-recovery)
one may minimise the observed penalised score with individual u,v,
orientation and prior weights, for common q.

The two local answers are cheap to approximate. On each local matroid
peel short circuits again, now always removing the most expensive
element, using reversed prices on L. Each removed label really loses.
When peeling stops, guess that all remaining labels win. There are
at most u+v bit errors across the two answers. Complement the left
answer. The exact local answers together disagree with G on 2d
bits by the [two counts](SPLIT_SAMPLE.md#why-partial-observation-is-sufficient).
So the expected mask error is at most u+v plus twice (3).
Only the chosen proposal needs any comparisons beyond the sample sort.

For fixed a,c and p = 1/ceil(log₂(2n)), this preprocessing costs
expected O(n) comparisons on every input. If (3) is O(n/D), where
D = b(1+log₂ b) and b = 1+log₂(1+log₂ n), [one repair on the full
instance](../repair/REPAIR_FRONTIER.md) gives exact expected linear
comparisons. The algorithm works without knowing the best deficit.
The guarantee still needs a suitable menu.

## Dense fundamental circuits, short collective witnesses

Over the binary field take m ≥ 5 coordinate vectors eᵢ and add
vᵢ = eᵢ + h, where h is the all-ones vector. With coordinates
cheapest every fundamental circuit at the greedy basis has size m.
But t₄ = 1. Two complete pairs give a four-circuit. A set with
at most one complete pair has size at most m+1. If it has a complete
pair it spans h and hence every represented coordinate, giving
nullity at most one. Without a complete pair, projecting modulo h
loses at most one rank from the corresponding coordinate subset.
One vᵢ and all coordinates except eᵢ attain one.

To realise this R in (2), append m fresh coordinates. Give each vᵢ
its own extra unit entry and let X be the m new unit vectors.
Take the old coordinates first, then the augmented vᵢ, then X.
The first 2m labels form G, d = m and L consists of loops.
With R first, (2) gives Binomial(m−1,p⁵). The fundamental test
with any fixed circuit cutoff eventually marks all m gains exceptional.

### Compressing a shared rank direction

There is a second option in (1). Suppose Q is a quotient of N on
the same labels with rank loss k. Then ν_N(T) ≤ ν_Q(T) ≤ ν_N(T)+k
for every T, by monotonicity of the rank difference under inclusion.
Apply (1) to Q to get

    ν_N(H ∩ S) + k ≥st Binomial((d−t_b(Q))₊, p^b).

Here k is paid **after** thinning. The same quotient can be used
for local prediction at k additional errors since greedy winners
of Q are winners of N. In the example, projecting R modulo h makes
each pair parallel. With b = 2 the residual nullity is at most one.
In fact on this order **z can be coupled within one of
Binomial(m,p³)**. Expose Y first. All retained Y win, so j is
exactly their nullity in R. If k pairs are fully sampled then
j differs from k by at most one. Projecting modulo h loses at most
one rank and leaves one vector per represented index, with at most
one dependence among distinct indices. Now X is independent, so each
of the j left losses survives exactly when sampled. Indeed contracting
unsampled X preserves losses and creates no new left losses by
the two counts. Thus z conditional on Y has law Binomial(j,p).
Use the same sequence of fresh coins to thin k instead. This changes
the result by at most one and k has law Binomial(m,p²).

## Checks

[Lean](../../LinearMatroid/PeelSample.lean) checks invariance of
nullity under reordering, the triangular witness count and detection
on retained winners. [The checker](../../scripts/check_peel_sample.py)
enumerates both orientations and all positive thresholds of (2) on
small binary and Vámos instances, and computes the dense example's
profile. The peeling construction, probability composition, quotient
argument and comparison bounds are written proofs.
