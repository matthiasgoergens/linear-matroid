# What would the hardest priors have to look like?

[Sequential testing](CLUSTER_TEST.md) gives a quantitative rate for adaptive lists and overlapping balls.

For a complementary argument allowing disjoint subproblems of total
size n, see [hard splits](../rivals/HARD_SPLITS.md).

The [posterior reduction](POSTERIOR.md) and [repair](../repair/REPAIR.md) can
be used together without paying a sorting bound on the repair frontier.
We get a stronger target for arbitrary matroids.

**Sufficient condition.** On every n-label matroid and every known
prior on orders with membership variance V > n/192, produce a list
of L ≥ 1 bases in expected O(n) comparisons. With probability at least
an absolute β > 0, at least one basis should miss at most k winners.
It suffices that

    L(k+1) = o(n)

uniformly, as n grows. L and k may depend on the matroid and prior.
The algorithm may depend on that prior, and can use the comparison
transcript to choose the list. **This would imply Las Vegas expected
linear comparisons on every input.** Even L = 1 is interesting here.
An o(n)-error prediction need only work occasionally. There is no
bound on its errors in the other cases.

We do not yet have the list generator. The proof isolates what any
counterexample has to resist, including adaptive local optimisation.

## Use the same rate twice

For a prior let its rate be the supremum over experiments of expected
squared movement of the membership marginals divided by expected
comparisons. The experiments can be adaptive. For a size ceiling N ≥ 2
let a be the infimum of the rates over all matroids of sizes 1 through
N and priors with V > n/192, capped at one. This a is positive since
sorting learns V. If the linear conjecture fails, a tends to zero by
the posterior reduction.

Take N with a < 1 and choose a prior of rate at most 2a in this class.
Call its size n. Along a sequence with a tending to zero, n must grow,
again by sorting. Two facts now hold simultaneously.

1. On this prior **every** experiment has gain at most 2a times its
   expected cost. Randomised experiments can include their independent
   coins in the transcript. Condition on the coins and average.
2. For **every** input of size m ≤ N, an exact solver costs at most
   K m/a expected comparisons, for an absolute K. Indeed at every
   diffuse posterior one can learn at rate at least a/2. Use the
   [posterior proof](POSTERIOR.md) with any rational rate between
   a/4 and a/2. Its finite minimax predictor costs at most 2m/a in
   expectation on each order with at most m/96 expected errors.
   The [three-child recursion](../repair/PREDICT.md) multiplies local costs
   by at most 32 including the linear filters. No larger matroids
   are needed. This is a finite-size bound and does not assume
   induction on a strictly smaller input.

Consequently an experiment using C ordinary comparisons and exact
matroid calls of total size W, both in expectation, has

    gain ≤ 2a C + 2K W.                                        (1)

Each call uses at most N labels with comparisons simulated from the
original weights at unit cost. Use fresh coins even for adaptively
chosen calls. The simulation may reveal more than their answers,
which only increases expected squared movement by conditional variance.

In particular, O(n) comparisons and o(n) total size of exact calls
cannot earn Ω(n) gain on these priors. At any smaller scale m the
same obstruction holds for O(m) comparisons and o(m) total call size
against a target Ω(m). This gives an alternative way to attack the
conjecture with access to smaller exact optimisations.

## How much mass can an adaptive list cover?

Suppose an experiment has spent C expected ordinary comparisons and
W expected total size in calls as above and now proposes a list.
Let β be the probability that the list hits radius k. For 1 ≤ k ≤ n
we have the quantitative estimate

    β = O(a + (a C + W)/n
            + min(1, a log(k+2)) L(k+1)/n
            + (k/n) (1+log(n/k))²).                            (2)

For k = 0 replace the last two terms by a L/n by exact duels and
verification. In particular L = O(n) works for fixed radius, as
[before](DUEL_BATCH.md). The key new range permits k growing almost
linearly, even if a is going to zero very slowly.

### Choosing one candidate

The [batched tournament](DUEL_BATCH.md) gives a prediction within
9k whenever the list hits. In its comparison budget we can replace
the log(k+2) factor by min(log(k+2), 1/a), up to an absolute constant.

Indeed the logarithm occurred only in solving small restrictions with
O(q) labels during each trial. Use the cheaper bound between rank-limited
merging and the size-ceiling solver. These calls are all on at most n
labels. The shared minima, selections and row tests still fit. The
same geometric series and final duels apply with the new price, giving

    O(n + L(k+1) min(log(k+2), 1/a))

expected comparisons. The bound is uniform over every list and order.
We may also take k=0 directly by comparing one symmetric exchange per
pair of candidates.

### Repairing the prediction only on covered runs

We cannot tell whether the list hit. First derive an expected budget
on every covered input, conditional on its realised list. Use fresh
coins throughout. In [two-sided repair](../repair/REPAIR.md#the-schedule) set

    P = ceil(min(n/k, 1/a)).

Use P as the price parameter called L in that schedule. At the frontier
invoke the size-ceiling solver. In the schedule's units, take one unit
to be a sufficiently large constant times 1/(a P) comparisons. This
pays the linear filters since a P ≤ 2, and pays the exact terminal
price K/a per label using P/2 units per label.

The same induction bounds the repair by

    O((n + P k (1+log P)²)/(a P))

comparisons. It uses only that the starting prediction has at most
9k errors, absorbing the nine in the constant. Here n/P ≤ an+k and
P ≤ 2n/k. Thus multiplying the repair budget by a gives at most

    O(an + k (1+log(n/k))²).

### Capping and earning gain

After generating the list, cap the combined tournament and repair
simulation at twice the sum of their covered expected budgets. This
cap counts actual comparisons, including those inside the solver.
On every covered realisation of the input and list, Markov guarantees
completion with probability at least half. Whenever it completes the
answer is exact, even if the list missed. The cap protects the cost
on uncovered inputs. The list generation itself need only satisfy the
prior-average bounds C and W.

Every completed leaf earns at least V²/n > n/192² by the
[short-list inequality](RARE_SCALE.md). Thus the gain is at least
β n/(2·192²). Apply the rate upper bound to the whole simulation,
including the initial list generation, to obtain (2).

For C = O(n), W = o(n), L(k+1) = o(n) the right side vanishes along
the chosen sequence. This contradicts constant coverage, proving the
sufficient condition. In particular taking a fixed list independent of
the weights shows that no union of that many balls carries constant
mass on these priors.

## Proof boundary

[RecordRate.lean](../../LinearMatroid/RecordRate.lean) checks the arithmetic
for a size-ceiling recursion, transfer, truncation and terminal-price
charges. [Repair.lean](../../LinearMatroid/Repair.lean) checks the underlying
two-sided price induction. Choosing the priors, composing randomised
algorithms, minimax and the asymptotic implications are written proofs.
