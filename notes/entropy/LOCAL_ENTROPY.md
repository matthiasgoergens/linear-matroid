# Local order entropy across matroid cuts

The [global entropy bound](ORDER_ENTROPY.md) can charge for an enormous
number of missing interleavings that have no effect on the answer.
Here we charge for interleavings only among labels that can still
change status. Everything below counts key comparisons; rank queries
and searching for a partition of the unweighted matroid are free.

## The algorithm

Fix **any** partition A₁,…,Aₖ of a known matroid M before looking at
the order. Write mᵢ = |Aᵢ|, Bᵢ = E − Aᵢ and

    rᵢ = λ(Aᵢ) = rank(Aᵢ) + rank(Bᵢ) − rank(E),    r = ∑ rᵢ.

Let G be the minimum greedy basis in a strict order. For each block
compute two sets by the deterministic median algorithm.

    Fᵢ = G(M / Bᵢ),      Pᵢ = G(M restricted to Aᵢ).

These are separate problems on Aᵢ. Commit Fᵢ, drop Aᵢ − Pᵢ and pass
Uᵢ = Pᵢ − Fᵢ **unordered**. Contract the committed labels F and solve
the restriction of M/F to U = ⋃ Uᵢ by the same median algorithm.
Use no earlier comparison transcript in this last call.

Indeed the three greedy tests on a label in Aᵢ condition respectively
on the cheaper local labels plus all, the cheaper, or none of the outside
labels. Diminishing returns gives Fᵢ ⊆ G(M) ∩ Aᵢ ⊆ Pᵢ. Subtracting
ranks gives |Uᵢ| = rᵢ. The optimum respects all fixings and the residual
bases lift with the same fixed part. This is the [cut reduction](../boundaries/BOUNDARY.md)
without requiring each child to sort its live labels.

## First bound, with arbitrary correlations

Let Πᵢ be the relative order inside Aᵢ, with Dᵢ = log₂(mᵢ!) − H(Πᵢ).
Let T record the three statuses of each label (committed, dropped,
live), and let R be the ordered list of live labels in the true global
order. T determines the residual matroid. Define

    D_live = log₂(r!) − H(R | T).

**Theorem.** The expected comparison count is

    O(n + ∑ Dᵢ + D_live).

Apply the global theorem twice per block to its marginal law. Condition
only on T to apply it to the last call, then average. The algorithm
requires no knowledge of the probabilities. In particular it remains
correct for every order. Conditioning on the entire comparison history
could give a much worse bound and is unnecessary.

A simple distribution-free estimate is D_live ≤ log₂(r!). Consequently
if r log₂(r+1) = O(n) and ∑ Dᵢ = O(n), the algorithm takes linear
expected comparisons **even for arbitrarily correlated block orders
and adversarial interleaving**. For example k equal blocks can share
the very same random permutation of their internal positions. The
global entropy can then be only log₂((n/k)!) bits.

## Sharper accounting for large interfaces

For each block write Tᵢ for the local statuses, Rᵢ for its internal
order of live labels, and Zᵢ = (Tᵢ,Rᵢ). These are analytical random
variables. The algorithm never constructs the lists Rᵢ. Let Z be
the tuple of the Zᵢ. Write W for the word of block names along R.
The two additional charges are

    C = ∑ H(Zᵢ) − H(Z),
    J = log₂(r! / ∏ rᵢ!) − H(W | Z).

C is total correlation of the local summaries. J measures how far
the live interleaving falls short of a uniform shuffle given those
summaries. Both are nonnegative.

**Theorem.** The same algorithm uses

    O(n + ∑ Dᵢ + C + J)

expected comparisons. In particular, it ignores correlations between
discarded parts of the orders that disappear from the summaries.

**Proof.** For fixed Zᵢ, the order on rᵢ specified labels is fixed.
At most mᵢ!/rᵢ! original orders can yield that summary. Hence

    H(Zᵢ) ≥ log₂(rᵢ!) − Dᵢ.

The pair (T,R) is equivalent to (Z,W), since W interleaves the lists
and the block names are recoverable from the labels. Thus

    H(R | T) = ∑ H(Zᵢ) − C + H(W | Z) − H(T),
    D_live ≤ ∑ Dᵢ + C + J + H(T).

Now H(T) ≤ n log₂ 3. Apply the first theorem. The selected labels are
weight-dependent, so simply assuming their order remains uniform
would have been unjustified.

**Independent local orders, adversarial shuffle.** Then C = 0 because
Zᵢ depends only on Πᵢ. Always J ≤ r log₂ k. Thus for independent
uniform local orders we get O(n + r log₂ k), even if the adversary
sees every local order before interleaving. For k = 1 the log term
is zero. More generally one may replace C by total correlation of
the original block orders by data processing.

## A regime where the sharper bound matters

Take k blocks of m = 2^k labels each, with k growing. Suppose each
cut has connectivity at most m/log₂ k. Take independent uniform orders
inside the blocks and concatenate the blocks in fixed order. Then

* The global deficit log₂((km)!/(m!)^k) is Θ(n log k).
* If the connectivities have the stated order, sorting the r live
  labels from scratch has an O(r log r) budget superlinear in n.
* The local algorithm has expected cost O(n), since r log₂ k ≤ n.

Such cuts can occur even in connected binary matroids. Take a common
space W of dimension h = floor(m/log₂ k) and disjoint private spaces
Vᵢ of dimension m−h−1 (take k ≥ 4). In block i use a basis of W,
a basis of Vᵢ and the sum of all those basis columns. Each block is
a circuit, and the copies of common basis vectors give parallel pairs
connecting the blocks. The intersection of each block span with the
outside span is exactly W. This example illustrates the comparison
budgets, without asserting that the matroid evades other solvers.

## Choosing the partition matters

On a doubled cycle with m original edges, group each parallel pair.
Its lower endpoint is empty, the upper chooses its cheaper edge.
The residual is a single cycle, so delete the largest survivor. This
uses exactly 2m−1 comparisons on any order (m pair tests and m−1
for the maximum). This corrects an earlier off-by-one in the global
example. The residual order can have entropy zero. Recognising the
rank-one or corank-one special case gives a stronger bound here than
the entropy estimate alone.

Instead put one copy of every edge in each of two blocks. Choose a
uniform permutation of edge positions and present both copies together
at each position, first block then second. Each marginal is uniform.
Each endpoint pair drops its own last edge, leaving a direct sum of
m−1 parallel pairs. A fresh global median solver that ignores components
spends Ω(m log m) on adjacent pairs. The residual term matters.

Even **independent** local orders do not suffice when there are many
poorly chosen blocks. Take a direct sum of parallel pairs (aᵢ,bᵢ).
Use blocks {bᵢ,aᵢ₊₁} and singleton ends a₁,bₘ. Each block is free and
its complement spans. Draw every two-label order independently.
Orient the path on pair indices according to these comparisons and
take any topological ordering. Emit each pair consecutively in that
ordering. All requested local orders hold, but every pair is adjacent
and all labels are live. A fresh median partition hits at most one
pair; even arbitrary balanced pivots need logarithmically many levels
on a linear population. Here C = 0 and the shuffle can be expensive.
Neither example is a lower bound for unrestricted algorithms.

## Scope and verification

[LocalOrder.lean](../../LinearMatroid/LocalOrder.lean) proves the sandwich,
the exact width identity and the residual greedy rule for a general
unit-increment, diminishing-returns rank oracle. The entropy accounting
and applications are written proofs. [scripts/local_order.py](../../scripts/local_order.py)
uses median-of-medians partition, loop/coloop removal and rank-one
shortcuts. It counts key comparisons and is intended for small examples.
Run `python3 -B scripts/check_local_order.py`. Independent binary greedy checks
cover 9,000 inputs. On adjacent copies of a doubled cycle the code gives

| Labels | Parallel partners together | Copies on opposite sides |
| ---: | ---: | ---: |
| 32 | 31 | 285 |
| 64 | 63 | 806 |
| 128 | 127 | 1,901 |
| 256 | 255 | 5,002 |

These are counts of the specified implementation, not optimal constants.
Block choice can depend on the matroid alone, for instance by minimising
∑ λ at prescribed sizes. If it depends on weight information, the
analysis must use the corresponding conditional laws and pay for
choosing the partition. Finding useful blocks on unrestricted inputs
remains open.
