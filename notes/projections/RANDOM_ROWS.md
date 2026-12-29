# Random pivots turn small rank gaps into exact optimisation

A single [small-release pass](RELEASE_ALIGNMENT.md) certifies many
winners when cheap prefixes lie close to spans of reference rows.
Here is an **exact** algorithm under an average gap condition on
the two original orientations. It only uses singleton releases.
There is no hypothesis on recursive subproblems.

Choose any basis B in a rank-r matroid, and independently any basis
D in the dual. Minimise with a strict order and use the reversed
order in the dual. For the prefix Pₖ ending at the kth greedy winner
in one orientation define

    wₖ = min { rank(Pₖ ∪ E) − k : E ⊆ B, |E| = k },
    A(B) = Σ_{0 ≤ k < r} wₖ.

Use the empty prefix for k = 0. Define A*(D) in the other orientation
with its own ranks and prefixes.

**Theorem.** Exact optimisation costs expected

    O(n + A(B) + A*(D))

weight comparisons on each input, plus the cost of choosing the
references. In particular a bounded average gap suffices. Neither
the gaps, the prefixes nor their approximating sets are inputs.
Unweighted matroid computations are free.

## Algorithm

Run [two-copy nomination](PREFIX_ROWS.md#algorithm) with one change.
When several rows nominate the same label, choose the row to drop
**uniformly at random** from that group, using fresh coins.

In one copy let R be the current reference rows and K the winners
already contracted there. Each row b nominates the cheapest candidate
outside the span of K ∪ (R − b), possibly b itself. For each distinct
nominee x drop one pivot row b from its group and contract x.
Record the assignment b ↦ x. In the dual a winner certifies an
original loser. Keep the two row sets and contractions separate.
Only the pool of candidates is shared. Remove all nominees from this
pool after both copies finish the round.

Here is a way to check the invariants. For J ⊆ B let F(J) be the
free greedy winners with B − J contracted. This set has size |J|
and grows with J. Initially K = F(∅). If K = F(J), R = B − J,
then K ∪ R is a basis. The nominee of b is exactly the unique new
winner in F(J+b). Indeed the hyperplane in the test contains all
cheaper labels, so the first label outside it wins with R − b
contracted. This answer is outside K and is a global winner.
Consequently no candidate previously removed by the other copy is
needed, even when it is still a structural row. All distinct
nominees persist on releasing their chosen pivots together. Counting
shows that K enlarged by those nominees is exactly the new F.
Thus the pivot releases within a round can be serialised in **any**
order, with the same assignment.

At the start of a round the two row counts sum to the number of
remaining candidates. [Batched minima](../../THEORY.md#verification-and-sampling)
therefore cost expected linear comparisons in this sum conditional
on the current state. The sum counts exactly the row visits in this
round. Both copies finish, since a nonempty row set makes progress.

## Why two different pivot histories stay close

Fix one orientation and the actual prices. Any permutation of row
releases assigns each row to the one new winner it exposes. Write
p(b) for that winner's index in the price order of the r winners,
starting at one. Let q be the assignment of any other path, for
instance one releasing rows in public ID order. Both are bijections.

For any k, the rows assigned indices above k form a basis of

    Nₖ = (M / Pₖ) restricted to B,

where contracted labels are retained as loops. To see this, just
before releasing b let T be the rows that will remain contracted.
The number of free winners through Pₖ changes by

    1 + rank(Pₖ ∪ T) − rank(Pₖ ∪ T ∪ {b}).

This is zero precisely when b raises rank over Pₖ and T. Reading
the row permutation backwards is exactly greedy in Nₖ.

Take a minimiser E for the cut. Its rank in Nₖ is wₖ, so either
path assigns at most wₖ members of E late. Each path assigns exactly
k rows early. Hence its early set differs from E in at most 2wₖ
members in symmetric difference. Comparing the two paths and
summing over cuts gives

    Σ_b |p(b) − q(b)| ≤ 4 A(B).                                 (1)

This holds for every pair of paths. The approximations E can be
chosen separately at every cut. Tracking how a minimiser changes
after an individual contraction is unnecessary.

## Why a random pivot pays for every row in its group

Fix q before the random run. Condition on everything up to forming
the groups in a round. For a nominee at price index i with group
size s, its pivot b has p(b) = i. The s possible q(b) are distinct
integers. Their total distance to i is at least ⌊s²/4⌋, as is seen
by filling the nearest positions first. Thus

    s ≤ 1 + 4 E[|p(b) − q(b)| given the groups].

Each pivot appears exactly once. Sum over the rounds and use (1)
on the realised path. Expected row visits in this copy are at most
**r + 16 A(B)**. Summing the two copies proves the theorem.

More generally any fixed bijection q works in the averaging step.
For instance, bound the cost by r plus four times the maximum
distance from q over just the paths possible under the nomination
rule. The algorithm need not compute q. One can also charge selected
nominees by the [maximum circuit bound](PREFIX_ROWS.md#why-old-prices-still-apply)
instead, since that bound holds for every pivot choice.

## An example with long circuits and a bad fixed pivot rule

Represent a matroid by [I | X] with r rows. Take the identity
columns as reference, and the X columns as dual reference. Suppose
that within each family the prices increase in index order, with
**arbitrary interleaving**. Assume X is invertible and that for every
k the southwest rectangle X[k+1..r, 1..k] has rank at most d.

By the kth winner the prefix has used at most k labels from either
family, since each family is independent. Adjoining the first k
identity columns therefore leaves rank at most k+d. In the dual the
matrix in reference coordinates is −Xᵀ with the indexing reversed,
so the same rectangle bound holds. This gives O(n(1+d)) expected
comparisons. The algorithm needs only the two references. It never
sees the index orders, matrix or d.

Take X = I + 11ᵀ over the rationals and all X labels first. Here
d = 1. In the primal all rows initially nominate the first column.
Always dropping the smallest remaining index leaves one group again.
After j such pivots the remaining matrix is the Schur complement
I + 11ᵀ/(j+1), as follows by one elimination step. Thus this pivot
rule makes r(r+1)/2 primal row visits, although the random rule
has linear expected visits. The large groups also force quadratic
total maximum circuit prices for this reference. This separates
scan costs, without asserting a quadratic comparison lower bound.

At the other extreme, in a balanced uniform matroid with all
outsiders cheapest and complementary references, wₖ = min(k,r−k).
The same nominee wins every row in a round for any pivot rule.
Selection solves that case. The gap theorem does not yet give a
choice of references with linear total cost on arbitrary inputs.

## Checks

[RandomRows.lean](../../LinearMatroid/RandomRows.lean) checks the late
row test from the two prefix identities, the rank charge, the
two-path displacement bound given those tests and the permutation
counts, and the group inequality with the denominator cleared.
The serialisation, dual algorithm and conditional expectation argument
are written proofs. [check_random_rows.py](../../scripts/check_random_rows.py)
runs both copies and enumerates every joint pivot history on every
labelled matroid through four elements, every basis with its
complementary dual basis and every order. It checks 4,203 instances
and 5,511 histories, including the reverse greedy basis condition
at every winner cut and the expected scan bound with exact fractions.
