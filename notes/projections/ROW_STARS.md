# Sampling one endpoint of a two-row witness

**[Two extra releases](PAIR_ENERGY.md).** After one exact random
projection the pair solver covers all three-row witnesses touching
the sample. A second-moment overlap criterion for arbitrary matroids
now suffices at twelve times the previous threshold.

Suppose a winner can be seen in some two-row projection. We can now find the
[entire pair union](TABLE_ROUTE.md) in expected linear comparisons.
Here is a different tradeoff for counting sample hits. It suffices to hit **either** endpoint.
Many pairs sharing one row can therefore be particularly useful.

## What to count

Fix a reference basis B of rank q, break ties consistently and minimise.
Let F(S) be greedy after contracting B − S, excluding the contracted
labels and **retaining every other label**, including rows in S.
Write G = F(B). For each x in G define

    Aₓ = {i in B : some j in B has x in F({i,j})},   dₓ = |Aₓ|.

Allow j = i. A singleton winner has dₓ = q by monotonicity. A winner
with no pair witness has dₓ = 0. These sets depend on the hidden
order. The algorithm never has to construct them.

Choose S ⊆ B. Solve F(S) once. At the basis (B − S) ∪ F(S), in one
shared minima batch have each still contracted j nominate the cheapest
possible replacement for itself, including itself. By the
[release identity](RELEASE_OVERLAP.md#the-algorithm) the output is

    H(S) = F(S) ∪ ⋃_{j in B − S} F(S+j) ⊆ G.

If i in S witnesses x together with j, then {i,j} ⊆ S+j. Decreasing
the set of contractions preserves greedy winners. Thus

    {x : Aₓ meets S} ⊆ H(S).

The same proof allows a witness of any size with at most one row
outside S. The union can be larger than the pair prediction.

For independent inclusion probabilities pᵢ put uₓ = ∑_{i in Aₓ} pᵢ.
Conditional on the order and the choice of probabilities,

    E |H(S)| ≥ ∑ₓ (1 − ∏_{i in Aₓ} (1−pᵢ)) ≥ ½ ∑ₓ min(1,uₓ).

Indeed (1+uₓ) times the miss probability is at most one by induction.
In particular at uniform probability p = 2^(−t) the lower bound is

    (p/2) ∑ₓ min(dₓ, 2^t).                                      (1)

This uses distinct endpoints. For a star with q−1 edges, waiting for
both endpoints of some edge would succeed with probability at most p.
Here the probability is at least 1−(1−p)^q.

## An unconditional constraint on any counterexample

Let R be the largest exact expected comparison cost per label over
matroids of sizes 1 through N and priors on their orders. As in
[hard splits](../rivals/HARD_SPLITS.md#choosing-a-single-hard-sequence), trees must
be correct on all orders. Here use the **plain denominator n**. Finite
minimax gives exact solvers costing at most Rm in expectation on every
m-label input through the ceiling. Fix a maximising prior on n labels,
with R positive.

Any experiment with C expected ordinary comparisons and exact calls of
total expected size W (each at most N) that certifies D distinct
memberships satisfies

    E D ≤ W + C/R.                                               (2)

Contract certified winners, delete certified losers, and solve the
remaining minor. Its expected cost is at most R(n−E D), so (2) follows
from optimality of Rn on this prior. Calls must simulate comparisons
at unit cost. Randomness can be averaged since correctness is universal.

Allow O(n) expected comparisons to choose B, polarity and S adaptively.
With t nested half restrictions the [projection solver](RELEASE_OVERLAP.md#paying-for-the-exact-projection)
costs O(n) expected ordinary comparisons including nominations and at
most n/2^t + 2t E|S| in expected exact call size. The smallest restriction
accounts for the first term. At each ascent the expected filtered size
is at most twice the projected rank. Thus, simultaneously for every
such strategy on this prior,

    E |{x : S meets Aₓ}| ≤ n/2^t + 2t E|S| + O(n/R).             (3)

Taking uniform fresh coins and using (1) gives

    E ∑ₓ min(dₓ, 2^t) ≤ 2n + 4t E q + O(2^t n/R).                (4)

If linear comparisons fail, R grows unboundedly. For every fixed t the
last term becomes o(n). The same prior must resist every cheap choice
of coordinates, including a choice between the primal and reversed dual.
The denominator matters here. We do not assert the additional entropy
properties of the differently weighted maximisers in hard splits.

Conversely, on arbitrary inputs a cheap choice achieving an expected
left side in (4) larger than 2n + 4t E q by δn for fixed t and δ > 0
would bound R by an absolute constant, just by testing the maximiser.
The choice may depend on the prior. Equivalently, one may try to beat
(3) directly by a linear margin. For a given prior and basis, maximising
expected coverage at fixed sample size is a finite search over row sets
with free structural computation. The expected coverage is a monotone
submodular function, since each order gives an ordinary union of sets.
No comparison algorithm for discovering the hidden Aₓ is assumed.

## A sharp test of the scale

Take q = 2^h leaves in a binary tree. Use their unit vectors as B over
the binary field. Give the following columns cheaper weights than B,
in the displayed order.

1. The all-ones vector.
2. For each internal node, the indicator of its right child, with
   ancestors before descendants.

These q columns form a second basis. After the constant column, each
prefix spans exactly the indicators of the current partition classes.
Splitting a class supplies its right indicator and subtraction supplies
its left indicator. Projecting onto S therefore counts precisely the
classes meeting S. So F(S) for nonempty S consists of the constant and
the nodes with sampled leaves on **both** sides. H(S) consists of the
constant and the nodes with sampled leaves on **either** side, also
for empty S. Each node's Aₓ is exactly its subtree's leaf set.

In a comb the sizes are q for the constant and q,q−1,...,2 for the
nodes. A single well-chosen deepest leaf exposes the entire answer.
In a perfect tree there are q/2^j nodes of size 2^j, j = 1,...,h.
Adding the constant gives exactly

    ∑ₓ min(dₓ,2^t) = (t+1)q                 (0 ≤ t ≤ h).

Even knowing the order, any s ≥ 1 leaves expose at most

    1 + ∑_{l=0}^{h−1} min(2^l,s) ≤ 1 + s(2 + log₂(q/s))

labels, by counting occupied nodes at each depth. For s a power of
two, taking one leaf per subtree at depth log₂ s attains the sum.
Thus (3) has the right logarithmic scale for this one batch at this
basis. Both trees have **all q winners** visible in pairs. The example
places no lower bound on other basis choices or on optimisation.

## More freedom in a linear representation

In a represented matroid we can also index the rows by any O(n)
linear functionals, even dependent ones. Define F(S) by applying the
functionals in S to the columns, then running greedy on those images.
Independence of a new column from its predecessors persists on adding
coordinates, and implies the original greedy test. Adding one functional
raises total rank by at most one. When it does, the earliest column
outside the span of the images of F(S) in the enlarged projection wins,
since every earlier column is in that span. It is the only new winner.
The relevant sets are structural once F(S) is known. One minima batch
again suffices. This proves (3) for such tests on represented instances
of the record game. In (4) replace q on the right by the number of
functionals. The rank ceiling for a sample is still |S|.

## Checks and scope

[Lean](../../LinearMatroid/RowStars.lean) checks the rank-test implications,
one-endpoint rule, rational product inequality and scalar deductions
(2) and (4) given the cost and coverage premises. The nomination
algorithm, comparison accounting, record argument and examples above
are mathematical proofs. [Executable checks](../../scripts/check_row_stars.py)
compare actual cocircuit nominations to pair coverage on 8,088 ordered
binary instances and check both tree families through eight leaves.
The missing step is a strategy beating (3) on every possible hard
prior, or a different experiment with a surplus in (2).
