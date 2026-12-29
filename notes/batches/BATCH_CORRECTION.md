# Correct many predicted bases on the same keys

[Choosing forecasts on nested samples](MENU_RETURN.md) recovers
every minimum-error option in each of many menus.

[Local core accounting](LOCAL_CORE_BILL.md) reduces the cubed double
logarithm in the uneven bound to b(x) L(x), where b is the double
logarithm and L is the general optimisation rate at size x.

[Capped correction](CAPPED_BATCH.md) recovers just the predictions
within their individual budgets and flags every overflow.

[Joint repair](../repair/JOINT_REPAIR.md) charges the linear term once across
all rows, plus a double times a triple logarithm per erroneous bit.

[One joint forest](JOINT_FOREST.md) gives O(n log log n + h)
expected comparisons for any batch of unordered bases or submodular
greedy increments with an h-bit description of the joint answer.

Give each of any finite list of matroids on subsets of n common
labels a reference basis Bᵢ. Let Gᵢ be its true greedy minimum basis
in the same strict order. Put kᵢ = |Gᵢ − Bᵢ| and Q = Σ kᵢ².

**Theorem (written proof).** Recover all Gᵢ in expected

    O(n log₂(2 + Q/n))

weight comparisons on each input. No error counts are supplied.
Structural work is free. Thus any number of correct predictions
can accompany a batch with Q = O(n) at linear cost. One can also
sort each list of changes by learning cliques on the symmetric
differences with the [graph bound](BUCKET_GRAPH.md).

For arbitrary predicted sets take nearest bases in symmetric
difference by unweighted search. Their distance from truth is at
most twice the original distance by the triangle inequality.

## Two restorations suffice

In one problem write B for the reference rows and X for the outsiders.
Let F(A,C) denote the greedy basis on A ∪ C after contracting B − A
and deleting X − C, for A ⊆ B and C ⊆ X. It has size |A|. The number
of winning outsiders equals the number of losing rows. This number
only increases as either argument grows. Adding outsiders preserves
row losses. Releasing rows preserves outsider wins because the
predecessor set at each old outsider can only shrink. Thus the count
never exceeds k, including for every possible sample.

Use one fresh fair coin per **label**, shared by all problems. Write
S,T for the retained rows and outsiders of each problem. Recurse once
on the common sample, with reference bases S. Then follow just one
path around the [four corners](../repair/SQUARE_REPAIR.md#four-corners).

    F(S,T)  →  F(B,T)  →  F(B,X)

Stop on at most one common key. A full sample simply repeats the
call. The common size goes to zero almost surely.

The second arrow restores outsiders to a restriction. The first is
the same operation in the reversed dual of the target minor. Indeed
contraction of B − S becomes deletion there, T is the dual reference
basis, and the source dual answer is (S ∪ T) − F(S,T). Complement
the answer on B ∪ T to return to the primal.

In the working polarity let D be the known source optimum. It spans
the target since all reference elements in that polarity are present.
For every missing label x keep it if some member of its fundamental
support in D is heavier than x. This is exactly the test that x wins
when restored alone, by greedy prefix closure. Loops fail. Run all
these tests together by [sparse maxima](SPARSE_MAXIMA.md), guessing
x maximal in its support plus itself. Only kept labels cause errors.

All dropped labels lose even when restored together. Every old loser
also stays out. Thus the target answer is the optimum on **D plus
the kept labels**. If there are ℓ kept labels this restriction has
corank exactly ℓ. Solve its reversed dual by [batch bases](BATCH_BASES.md)
and complement within the restriction. This pays for ℓ² in the batch
parameter even if D is enormous. Finish the entire first arrow before
building requests for the second. Use fresh randomness in each solver.

## Why the bill depends on errors

For each arrow separately fix the opposite side's bits (T on the
first arrow, no conditioning needed on the second). In working order
scan the target, always admitting reference labels into the prefix.
At each other label test whether it raises rank over the admitted
prefix **before** revealing its bit. Admit it on heads. This is only
an analysis of the filter. Light tails are exactly the kept labels.
Light heads are winning sampled outsiders in this polarity, hence at
most k on every tape by monotonicity.

Consequently the number of light tests is dominated by the waiting
time for k heads. The bits at those tests are fresh, and after k
light heads even one further light test would permit a continuation
with k+1 heads. For k = 0 no test is light. In particular

    E ℓ ≤ 2k,      E ℓ² ≤ 4k² + 2k ≤ 6k².

At depth j, conditional on entry, the same bounds hold with the
original kᵢ since every sampled problem has at most that many errors.
Do not condition on the child answers when estimating these moments.
Across problems no independence is needed.

For m active keys the filter pays for Σ ℓᵢ and the solver for Σ ℓᵢ²
inside the logarithm. Both have expectation O(Q). By concavity of
m log₂(2+q/m) in (m,q) and E m ≤ n/2ʲ, their expected cost is

    O((n/2ʲ) (j + log₂(2+Q/n))).

Use zero cost on stopped paths. Summing proves the theorem.
The worst-family scale is sharp already for one rank-one request
per pair within disjoint b-label blocks. Q ≤ nb and the answers
sort each block.

## A second bound for uneven error counts

Write b(t) = 1 + log₂ log₂(2+t). For unordered answers the same
algorithm with another dispatch rule costs

    O(n + Σ kᵢ b(kᵢ)³).

At depth j put D = 2^(2^(j/2)). After filtering we know each ℓ.
Send ℓ ≤ D to batch bases as above. Use ℓ²/D as the additive charge
by pulling D outside the logarithm and applying log₂(2+x) = O(1+x).
This gives

    O(m 2^(j/2) + Σ_{ℓ≤D} ℓ²/D).

This latter charge would still recur forever for a fixed small k
if D were fixed. Its expectation per problem is O(min(k,k²/D)).
For ℓ > D use [unordered batch bases](GROUP_REPORT.md#unordered-batch-bases-with-arbitrary-ranks)
at cost O(m + Σ ℓ b(ℓ)²). For k ≥ 1 the expected charge here is
O(k b(k)²) by the second moment and b(t)²/t decreasing up to a
constant for t ≥ k ≥ 1 (differentiate for large t).
When D ≥ k² it is also O(k²/√D) since b(t)² = O(√t).
There are O(b(k)) levels before D reaches k². Beyond that point
the tail sums to O(k) since D grows by at least a fixed factor.
Zero errors cost nothing per problem. The sparse filters themselves
sum to O(n + Σ kᵢ) by the earlier logarithmic calculation with first
moments. This proves the second bound without guessing any kᵢ.

## Checks and application

[Lean](../../LinearMatroid/BatchCorrection.lean) proves the moment bound
for adaptive binary trials with a pathwise head cap. The matroid
interpretation, recursive algorithm and expectations above are
written arguments. [Small tests](../../scripts/check_batch_correction.py) check
both paths around the square by rank scans. See [cut loads](../cuts/CUT_LOAD.md)
for simultaneous requests that produce an exact single basis.
