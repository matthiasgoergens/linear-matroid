# Any fixed advantage on random linear targets suffices for binary matroids

[Parity groups](PARITY_GROUPS.md) give a weak prediction test on arbitrary matroids using parities of the actual basis.

There is an alternative to predicting basis membership. Give the
algorithm a full row rank binary matrix A with n columns, a uniform
right-hand side z, and access to comparisons of column weights.
Break ties publicly. In

    A x = z   over F₂

prefer zero at the **most expensive** coordinate on which two
solutions differ. Call the preferred vector x(z). This is a
lexicographic problem. There is no Hamming weight objective.

**Equivalence.** The following statements imply each other.

1. Every binary matroid admits exact minimum basis optimisation in
   expected O(n) comparisons on each weight order.
2. For some absolute δ > 0, we can predict an arbitrary n-bit mask
   agreeing with x(z) on at least (1/2 + δ)n bits in expectation
   using expected O(n) comparisons.
3. For some absolute ρ > 0, we can return x(z) exactly with
   probability at least ρ using expected O(n) comparisons.

In 2 and 3 both expectations include the uniform z and private
randomness. They must hold for **every** matrix and **every** fixed
weight order. The predictor sees z. It need not satisfy the equations
or indicate whether it has succeeded. Structural work is free.
A binary representation can be found by unweighted search. Constants
in the reductions can be very large.

The fair-bit benchmark here concerns the coordinates of a solution,
not membership bits in a basis. In low rank even predicting zero
everywhere may suffice for a particular system. The reduction uses
a padded system with many extra cheap variables.

## Why linear targets

Fix the actual minimum basis G. The unique solution supported on G
is x(z). Indeed if a different feasible solution beats it, the most
expensive changed coordinate belongs to G and is spanned by cheaper
columns of their difference. This contradicts greedy acceptance.
In particular x is linear in z, and for uniform z its coordinates on G
are independent fair bits. Computing G therefore proves both prediction
statements. If every target were answered correctly, each answer would
give a random half of the winners.

Two obstacles remain. A small bit advantage need not yield any correct
vector directly. And a predictor that sometimes gets the whole vector
right might systematically fail on a particular set of targets.

## From bit advantage to a whole solution

Assume 2 with 0 < δ ≤ 1/2. Add m = O_δ(n) variables y and equations

    y + C x = b,

placing every y cheaper than every x in a fixed known order. The new
matrix still has full row rank. Draw b independently and uniformly.
Thus (z,b) has exactly the required distribution. The new preferred
answer is (x(z), b + C x(z)), as y is uniquely forced once x is fixed.

Choose C so that for any two distinct inputs the sign vectors
((-1)^{(Cx)ᵢ}) have normalised inner product at most δ²/2.
Independent uniform rows work with positive probability for sufficiently
large m/n. For each nonzero difference the signs are independent fair
signs, so the upper tail is at most exp(−mδ⁴/8), and there are fewer
than 2^n differences. Find a good matrix by enumeration. Also take
m ≥ 2n/δ.

Remove b from the predicted y bits. Their expected fraction correct
is at least 1/2 + 3δ/4, even allowing perfect predictions on all
original variables. With probability at least δ/2 the agreement is
at least 1/2 + δ/2, since the extra gain on that event is at most 1/2.

Enumerate all feasible x attaining that agreement. There are at most
2/δ². Indeed normalise each sign vector to unit length. The sum of t
listed vectors has inner product at least tδ with the unit forecast,
and squared norm at most t + t(t−1)δ²/2. Cauchy gives the bound.
Choose the preferred listed solution. Each duel needs at most n−1
comparisons to find the most expensive differing column. On an empty
list return any feasible solution. Whenever the true vector was listed
it wins. This proves 3 with ρ = δ/2.

## From occasional success to a reliable basis prediction

Assume 3. Ensure every reply is feasible by checking the equations
for free and substituting an arbitrary solution if needed.

Fix a sufficiently large constant k depending only on ρ. Take k
independent uniform right-hand sides, the columns of a matrix Z.
Ask the predictor on Zt for every nonzero t in F₂^k, with fresh
coins. These queries take O_ρ(n) expected comparisons by their
individual uniform laws. Set the reply at zero to zero.

**Combine before choosing.** Take the linear span of all pairs
(t, reply(t)). For each t keep the preferred vector w(t) among all
pairs with that first component. The pool size is bounded by
2^(2^k), independent of n. All its vectors are feasible for their
targets, so the comparisons again cost O_ρ(n). If U is the span
of the indices answered correctly, then

    w(t) = x(Zt)     for all t in U.

Indeed linearity puts every one of these true vectors in the pool.
The algorithm never needs to identify U.

Take c = ceil(log₂(4/ρ)). With probability at least 1−1/192 we
have dim U ≥ k−c for large enough k. Distinct nonzero binary indices
are linearly independent in pairs, so their right-hand sides and
success events are pairwise independent. For N = 2^k−1 the count
has mean at least ρN and variance at most N. Chebyshev bounds the
probability of fewer than ρN/2 successes by 4/(ρ²N). At least that
many successes span a space of size at least 2^(k−c).

**Select by support alone.** Find any subspace V of dimension k−c
for which the union of supports of w(t), t in V, has size at most
r = rank A. Pad the union arbitrarily to r labels. If no such V
exists use any r labels. On the good event one exists inside U.
Even an adversarial choice of an admissible V agrees with the truth
throughout U ∩ V, whose codimension is at most 2c.

For a winner i write aᵢ for its k-bit pattern across the k true
solutions for the columns of Z. Thus x(Zt)ᵢ = aᵢ · t. The r patterns
are independent uniform k-bit strings. Every missed winner on the
good event has pattern in (U ∩ V)⊥, a set of size at most 2^(2c).
The set can depend on all the answers.

Let mₐ count occurrences of pattern a. On the good event the square
of the miss count is at most 2^(2c) Σₐ mₐ² by Cauchy. Counting equal
ordered pairs gives E Σₐ mₐ² = r + r(r−1)/2^k. Thus the expected
fraction missed, including failure, is at most

    1/192 + 2^c √(1/r + 2^(−k)).

Choose k and a constant rank cutoff large enough that this is at
most 1/96 above the cutoff. Below it, repeatedly take the cheapest
column outside the current span in at most rn comparisons. Rank
zero is free. This yields an r-label prediction with expected
misses at most n/96 on each order.

Apply [prediction and repair](../repair/PREDICT.md). Its recursive
restrictions and reversed duals stay binary. All choices of right-hand
sides are fresh at each call. This gives an always correct expected
linear solver, completing the equivalence.

## Scope and remaining question

The proof needs the linear map from targets to preferred answers.
It does not give a weak predictor or extend that map to arbitrary
matroids. Unlike [individual log loss](../repair/CONFIDENCE_REPAIR.md),
even an arbitrarily small fixed advantage suffices for this different
prediction task. One possible next step is to exploit that all the
random bits on G are independent conditional on the order, even
though G itself can have arbitrary structure.

[Lean](../../LinearMatroid/LinearTargets.lean) checks the closure of
successful replies under sums given the tournament conditions, the
support implication for missed labels, the multiplicity inequality
and the final scaled error arithmetic. The list bound, linear algebra,
probability and algorithmic reduction are written proofs.
[Small tests](../../scripts/check_linear_targets.py) deliberately
fail off a fixed subspace of right-hand sides. They check every
admissible subspace in 200 examples, using full order only as a
reference implementation of the tournament.
