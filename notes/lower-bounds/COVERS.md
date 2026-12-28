# Certifying decisions with many local computations

Fix a strict order and write B for the minimum basis of a matroid M on E.
An exclusion from B is an inclusion in the maximum basis of the dual.
The information we want from a local solver is a **safe rejection**.

## A single restriction

For x in A let L be the elements cheaper than x. If x belongs to B then

    r(L + x) > r(L)  implies  r((L ∩ A) + x) > r(L ∩ A).

This is diminishing returns. Hence B ∩ A is contained in the local minimum
basis B_A. Given any K_A ⊇ B_A within A, reject every element of A − K_A.
This remains valid when A was chosen after any number of comparisons.
It would be unsafe to accept every member of B_A. For example, the minimum
of one part of a rank-one uniform matroid can lose to a cheaper outsider.

The same reasoning works after contracting previously certified members and
deleting previously certified nonmembers. **Arbitrary contractions** can
invalidate a rejection. Contracting a nonoptimal element of a rank-one
matroid makes the true optimum a loop.

## Overlaps, weights and two passes

Take any realised list of tests (A_i,K_i). Define

    P = E − ⋃ᵢ (A_i − K_i)
    e_i = |K_i − B_{A_i}|.

A single rejection suffices, including for an element in many tests.
Thus B ⊆ P. Uncovered elements stay in P. If every element occurs at
least k > 0 times, double counting gives

    k |P| ≤ ∑ᵢ |P ∩ A_i| ≤ ∑ᵢ (r(A_i) + e_i) = C_P.

Repeated tests give the integer-weighted version, and clearing denominators
gives rational weights. The weights in this inequality need not be the
actual number of times a computation is performed.

Run a second family on the dual in the reverse weight order. Its surviving
candidates D contain E − B. Accept E − D, reject E − P and recurse only on
U = P ∩ D. Since P ∪ D = E,

    |U| = |P| + |D| − n
    k |U| ≤ C_P + C_D − k n

for a common multiplicity lower bound k. This is the content of
[`two_covers`](../../LinearMatroid/Reduction.lean). Soundness and cost are
separate. A useful family might have a loose counting bound because it
concentrates overlap on the rejected elements.

For a partition, the primal excess is bounded by

    |P − B| ≤ ∑ᵢ e_i + ∑ᵢ r(A_i) − r(E).

For two blocks the last two terms involving ranks give the connectivity
λ(A) = r(A) + r(E − A) − r(E). This suggests low-connectivity decompositions.
The same λ appears in the dual. In particular, if both passes on this split
have local error at most ε times block size, then |U| ≤ 2εn + 2λ(A).
The costs of *solving* the blocks still have to be paid. Recursing on
all blocks at every level need not give linear cost.

With a single test on the whole ground per pass the bound is just 2εn.
Fixing a constant fraction each round and spending O(n) comparisons on the
current n gives a geometric series. For example, for residual size ≤ 2n/3,
[`total_size`](../../LinearMatroid/Reduction.lean) gives total size ≤ 3n.
For a Las Vegas variant a conditional expected bound given the history
suffices. Iterate conditional expectations and sum the nonnegative costs.
A claim only for input traces fixed independently of the random bits
requires more care when a client generates the trace adaptively.

## A limit on using small restrictions

**Proposition.** For all sufficiently large r there is a binary matroid on
n = 2r elements consisting of two disjoint bases with the following
property. For *every* weight order, any collection of primal or dual
restriction tests of size at most r, with total participation L, certifies
at most O(L/√n) distinct decisions by local rejection. In particular,
L = O(n) gives only O(√n) decisions. This applies even to exact local
optima, arbitrary overlaps and adaptive choices of tests.

Here a decision means membership or nonmembership inferred directly from
an element being outside a local optimum, in the appropriate polarity.
All tests refer to the same original matroid or its dual. The proposition
places no restriction on what one might learn by combining the actual
comparison transcripts in other ways.

### Counting argument (formalised)

Suppose every tested restriction has nullity at most b and every one
of size less than g is independent. A test on A rejects at most
|A| − r(A) elements. If |A| < g this is zero. Otherwise it is at most
b ≤ b |A| / g. Summing over the tests bounds the union of decisions by

    g · |decided| ≤ b · L,       L = ∑ᵢ |A_i|.

See [`rejection_bound` and `barrier`](../../LinearMatroid/Barrier.lean).
The theorem allows different ranks and orders for each test subject to
the two hypotheses. It holds for each realised transcript, so randomising
the tests cannot improve the bound at the same expected participation.

### Existence of the binary examples (paper proof)

Let A be an r by r matrix of independent fair bits. Over the binary field
take the column matroid of [I | A]. Its dual has representation [Aᵀ | I]
because the row spaces are orthogonal and have complementary dimensions.
We prove three properties simultaneously.

1. **Two bases.** The probability that A is invertible is
   ∏_{j=1}^r (1 − 2^{-j}) ≥ 1/4. Separate the first factor and use
   ∏(1 − x_j) ≥ 1 − ∑ x_j on the rest.
2. **No short circuits on either side.** A fixed nonempty set of columns
   sums to zero with probability at most 2^{-r}. This is impossible for
   identity columns alone, and otherwise the sum is uniform. The same
   applies in the dual. In a binary representation every circuit sums
   to zero. Take g = ⌊r/10⌋. A union bound gives failure probability at most
   2 · 2^{-r} ∑_{i=1}^g binom(2r,i) = o(1), using
   ∑_{i=0}^g binom(2r,i) ≤ (2er/g)^g and log₂(20e)/10 < 1.
3. **Small nullity of every half.** A fixed r-subset containing j random
   columns also contains r−j identity columns. Eliminating those identity
   columns leaves a uniform j by j submatrix. For nullity ≥ t its kernel
   must contain a t-dimensional subspace. If j < t this is impossible.
   Otherwise each fixed such space is killed with probability 2^{-jt}.
   There are at most 4 · 2^{t(j−t)} choices. Count at most 2^{jt} ordered
   generator tuples and divide by at least 2^{t²}/4 ordered bases per
   space, using the product in step 1. Thus the probability for one
   r-subset is at most 4 · 2^{-t²}. Taking t = ⌈2√r⌉ and a union bound
   over at most 2^{2r} subsets gives o(1). The dual nullity of an r-subset
   is the primal nullity of its complement by the dual rank formula.
   Smaller sets inherit the bound by monotonicity of nullity.

The last two failures together have probability less than 1/4 for large r,
so some invertible A has both properties. Apply the counting argument with
b = t and g as above. No independence between these three events is needed.

**Extension.** Allowing domains up to r + s raises the nullity bound by at
most s, since adding an element increases nullity by at most one. Even
r + o(n) therefore gives only o(n) decisions for L = O(n).

### Extension to an evolving minor

Allow each test to work on a restriction of a minor obtained by contracting
and deleting any subset of the decisions already certified, in either
polarity. Still allow at most r original items per test domain. Count
only new decisions certified by local rejection. No such procedure can
certify a constant fraction of the ground set on these examples with
o(n log n) total participation.

Indeed, suppose d decisions have been made. In the chosen polarity let
C be the contracted set, with |C| ≤ d. Deletions outside a tested A have
no effect on its rank. Write ν for nullity. Then

    ν_{M/C}(A) = ν_M(A ∪ C) − ν_M(C) ≤ ν_M(A) + |C| ≤ b+d.

Here M can also denote the original dual. If |A| + d < g then A ∪ C
is independent, so the test certifies nothing. As long as 2d < g,
a productive test therefore uses at least h = ⌊g/2⌋ items and takes
the decision count to at most 2d + b. Discard unproductive tests from
this accounting. After k productive steps from zero the count is at
most (2^k − 1)b while 2 · 2^k b < g. The condition ensures by induction
that the estimate is still applicable at every step. The arithmetic is
[`productive_step` and `progress_bound`](../../LinearMatroid/Barrier.lean) with fuel equal to h times
the number of productive steps.

For L = O(n), k is bounded by a constant in this regime, giving O(√n)
decisions. More strongly, take k = ⌊(log₂ n)/4⌋. Then 2^k b = O(n^{3/4}),
so reaching even a fixed positive fraction requires more than k such
steps for large n and thus Ω(n log n) participation. The restriction
size limit also permits half of the *current* ground size, which only
decreases. This is **not a comparison lower bound**. Comparisons might
be reused across many calls, and even one local optimum may reveal more
through its comparison transcript than through the rejected elements.

### What survives the obstruction?

[One global pivot](../heaps/UPPER.md) solves this particular binary family in
expected linear comparisons. The same small nullity that blocks local
rejection makes the two child problems have small corank and rank.

* Domains substantially larger than half, including procedures that exploit
  low rank in a large domain.
* Global weight pivots, combined comparison transcripts and deductions
  outside the local rejection rule. These might seed enough contractions
  to evade the initial small-progress regime.
* A structural theorem that uses large girth *positively*. For instance,
  selection already certifies the lightest g−1 elements of these examples.
  This explains why the proposition is far from a lower bound on general
  optimisation. It separates two proposed strategies on the same instance.

A sharper target is a progress theorem combining quantile selection with
local certificates. A hard family would have to resist both. Another is
a repair algorithm, given a basis differing from the optimum in k elements
on either side, with O(n + k polylog n) comparisons. Knowing the distance
does not identify which elements may be contracted.

[Prediction repair](../repair/REPAIR.md) answers this last question affirmatively
by sampling only the predicted losers and alternating dual directions.
