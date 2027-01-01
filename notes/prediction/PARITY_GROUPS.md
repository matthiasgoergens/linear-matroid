# Predicting a slowly growing number of parity bits suffices

[One bit](PAIR_PARITY.md) suffices if we count pairs with both endpoints selected.

Partition N labels uniformly into g numbered groups of prescribed
sizes differing by at most one. Reveal the partition **before** any
comparisons. For each group predict whether it contains an odd number
of members of the minimum basis G. Use strict orders with public tie
breaks. The predictions need not be compatible with any basis.

Choose **any** schedule g = g(N) with g → ∞ and g/N → 0. Even
g = ceil(log* N) for large N works.

**Decision theorem.** Each of the following suffices for the general
expected linear comparison conjecture on arbitrary matroids. Each
also follows from it. Constants must be uniform over all matroids
and all fixed input orders.

* In expected O(N) comparisons predict an expected fraction at least
  1/2 + ε of the g parity bits correctly, for any fixed ε > 0
  below 1/2. The partition and private coins are both averaged.
* With a **depth** bound CN, guess the entire vector correctly with
  probability at least 2^(−(1−ε)g), for some fixed C and 0 < ε < 1.

The second condition allows extremely low success. The distinction
between depth and expectation there matters. A rare expensive solve
could otherwise count as a successful predictor. An exact linear
solver gives both statements, using Markov truncation for the second
at sufficiently large sizes. Finite exceptional sizes are immaterial.

This uses neither a binary representation nor linear dependence
between answers to different targets. The [binary result](LINEAR_TARGETS.md)
asks a different question about the preferred solution of equations.
Here the parities are taken directly on the original optimum.

## A conditional lower bound

If linearity fails, for every fixed C and every 0 < γ < 1 there
are arbitrarily large instances with an order prior on which
**every** depth-CN tree satisfies

    E max_y Pr[Y = y | partition, transcript] ≤ 2^(−(1−γ)g),     (1)

where Y is the vector of g parities. Include the independent private
coins in the transcript. The tree can depend on the partition and
prior. One global parity is always known from the rank, which is
consistent with (1) since γg tends to infinity.

For guessing the whole vector take γ < ε. For separate guesses,
the probability of reaching Hamming distance at most (1/2−u)g is
at most 2^((h₂(1/2−u)−1+γ)g) by the size of a binary ball. For
any fixed u > 0 below 1/2 choose γ small enough to make this vanish.
A predictor of expected cost KN and accuracy 1/2+ε could be stopped
at 4KN/ε losing at most ε/4 in expected fraction correct. Taking
u = ε/2 contradicts the resulting expected accuracy. This argument
uses the same fixed-input guarantee before averaging over the prior.

## 1. Most labels stay uncertain, with an exponential tail

Fix a small constant s in (0,1/4) such that

    (1−s)(1−s) ≥ 1−γ/2.

Put λ = s/32. Take a hard [local record](LOCAL_RECORD.md) of size b,
with prior π. The size b can depend on C and s but stays fixed as N
grows. Every initial winner probability lies in [2/25,23/25].
Call a label bad if its posterior probability leaves [1/25,24/25].
By the local squared movement bound, for every single-copy experiment

    E bad ≤ a' E comparisons,      a' = 625a/η.

Here a is the record price, η = 0.001, and we may make a' as small
as needed under failure of linearity. Require a'C ≤ λ/4.

Take m independent copies in direct sum with public consecutive weight
ranges, N = mb. At every leaf of a deterministic comparison tree the
posterior is still a product of local posteriors. Fixing the path imposes
separate constraints on the copies. Cross-copy comparisons have public
answers. Fix the partition and coins first, independently of the input.

With probability at least 1−exp(−Ω(N)), at most λN labels are bad.
Here are details to justify the tail under adaptive interleaving.
For one copy maximise E exp(t(bad − a' comparisons)) over pruned
trees. The resulting value V(t) is at most 1 + O(t²) as t decreases
to zero. There are finitely many trees and every linear coefficient
is nonpositive. For m copies the maximum is at most V(t)^m by the
[discounted product argument](SHUFFLED_LIST.md#knowing-the-counts-cannot-lower-the-asymptotic-price).
Indeed the stopping reward factors at each product cell, and a query
only changes one factor and multiplies by exp(−ta'). Equivalently
condition on the first query and induct on the number of unasked
comparisons. Redundant comparisons can only lower the reward.
More than λN bad labels at depth CN would make the exponent at
least 3tλN/4. Taking t sufficiently small and fixed gives the claim,
uniformly in the partition.

## 2. A grouping property robust to the choice of bad labels

Think of a copy as b labels assigned to group numbers. Fix any
constant K. With probability 1−exp(−Ω(N)) the following holds for
**every** assignment of sets Qᵢ of at most K group numbers to groups i.

    At most λN labels in total have a different label of the
    same copy in a group in Qᵢ, where i is their own group.

To prove it, first give all labels independent uniform group numbers.
For a fixed assignment a copy contains such a hit with probability
at most b²K/g, by considering ordered pairs. More than λN labels
requires at least λm copies with hits. By independence and a union
bound the failure probability over all assignments is at most

    (g+1)^(Kg) 2^m (b²K/g)^(λm).

Condition on the prescribed balanced counts. Those counts are a
multinomial mode by transferring a label from a larger to a smaller
group when sizes differ by at least two. This costs at most (N+1)^g
by counting possible histograms. In the log bound both g log(g+1)
and g log(N+1) are o(N log g). For the latter split at g = √N.
Thus the negative term −λm log g dominates even for very slow
growth of either g or N/g. The conditioned law is the required one.

## 3. Isolate independent sources for nearly all groups

Work now at a leaf satisfying both preceding bounds. Choose a constant
k with

    (1 + (23/25)^k)/2 ≤ 2^(−(1−s)).

Set p = s/4. Choose L so large that k(1−p^(b−1))^L ≤ s/4.
Use K = 1 + kL(b−1) in the grouping property above.

For each group i seek kL distinct copies each having exactly one
label in i, that label not bad. Require their sets of other group
numbers to be disjoint from one another **for this i**. If a maximal
collection falls short, put i and all its used other groups in Qᵢ.
Every nonbad label in i then has a fellow copy member in Qᵢ,
except possibly the chosen representatives themselves. For b ≥ 2
even the representatives have such a fellow member. The record has
b ≥ 2 because a singleton has deterministic membership. Use empty
sets for groups that succeed. Consequently all failed groups together
have at most 2λN labels. Each group has at least N/(2g) labels,
so at most 4λg groups fail.

The collections for different groups can overlap. To resolve this,
temporarily set aside each group independently with probability p.
For a successful group that stays, partition its collection into k
batches of L. In each batch the chance that no copy has all its
other groups set aside is at most (1−p^(b−1))^L by disjointness.
The expected number of groups lost to the three causes is at most

    (4λ + p + s/4)g ≤ sg.

Fix a choice leaving at least (1−s)g groups with one witness per
batch. Each witness copy now meets **exactly one** retained group,
in a single nonbad label. In particular the witnesses across all
retained groups are distinct. This choice depends only on the
partition and transcript. The algorithm need never find it.

## 4. Multiply conditional parity bounds

Condition further on the orders of every copy except the selected
witnesses. The witness copies keep their independent posterior laws.
Each retained parity is now a fixed bit flipped by k independent
bits with probabilities in [1/25,24/25]. Its absolute sign bias is
at most (23/25)^k by multiplying the individual sign expectations.
The retained parities are conditionally independent, so any prescribed
full vector has probability at most

    2^(−(1−s)²g) ≤ 2^(−(1−γ/2)g).

Average over the extra conditioning and add the two exceptional
probabilities exp(−Ω(N)). Since g = o(N) these fit in the slack
in (1). This proves the decision theorem.

The proof needs a growing number of groups so that a fixed hard
copy can meet many different groups. It leaves open whether a single
random bipartition with a constant parity advantage would suffice.
It supplies no predictor meeting either hypothesis.

[Lean](../../LinearMatroid/ParityGroups.lean) checks the movement
charge, group-count arithmetic, and the sign product and point-mass
inequalities. [ShuffleGame](../../LinearMatroid/ShuffleGame.lean)
checks the product induction for multiplicative rewards. The
probabilistic construction and reduction are written arguments.

## A fixed group size and an explicit accuracy threshold

There is a simpler version with different parameters. Fix an integer
t ≥ 1. Partition into random groups of **t labels each**, taking N
divisible by t. An expected linear algorithm on every input with
expected fraction correct uniformly above

    (1 + 0.653^t)/2

by a fixed positive gap would settle the general question. For t = 32
even 0.500001 suffices. For guessing the **entire string of t membership
bits within each group** instead, the corresponding sufficient threshold
on the expected fraction of perfect groups is 0.8265^t.

To see this, again take m independent copies with N = mb divisible by
t and comparison movement price a/η as small as desired. Let pᵢ and
qᵢ be the root and leaf membership probabilities. The [record
construction](LOCAL_RECORD.md#put-a-price-directly-on-errors-and-comparisons)
has average root minority probability at least 0.1735, since the
zero-comparison majority prediction is a competing tree. Thus the
root average of |1−2pᵢ| is at most 0.653 and the average of
max(pᵢ,1−pᵢ) is at most 0.8265.

Condition on the partition and seed. The single-copy movement
inequalities add by simulating all other independent inputs as
private randomness and charging only comparisons in that copy.
The resulting posterior is the product posterior already used
above. With expected total cost at most CN, averaging back gives

    E Σᵢ |qᵢ−pᵢ| ≤ N √(Ca/η)

by Cauchy. Public comparisons across copies require no simulation
cost. We can prune repeated questions and fix random tapes as usual.

In a group touching distinct copies the conditional optimal parity
success is (1 + ∏ |1−2qᵢ|)/2. For the whole string it is
∏ max(qᵢ,1−qᵢ). Both are at most their root versions plus
Σ |qᵢ−pᵢ| in that group by telescoping products in [0,1].
So the overall expected correction is at most t√(Ca/η). This
accounts for adapting to the grouping. Only the **root** quantities
are averaged as fixed numbers under a random group.

For that last average compare a random group to t uniform independent
labels. The probability two independent draws share a copy is at most
binom(t,2)/m. On distinct copies the two sampling models have the same
conditional law, and a group sampled without replacement has no larger
collision probability. Thus using the two root averages above costs
only O(t²/m) additive slack even allowing perfect answers on collisions.
First choose a sufficiently small price, then sufficiently many copies.
This contradicts any fixed improvement over the stated thresholds.
Unlike the growing-group theorem, this proof needs only expected
movement and gives no full-vector guessing exponent.
