# How much can a random order of whole blocks reveal?

**Update.** [Random depth-first orders](DEPTH_FIRST.md) handle
arbitrary binary series and parallel compositions. Keeping subtrees
together can cost a factor of order the square root of the depth.

Fix a matroid of rank r and **any** r-label prediction B, possibly
dependent. Call labels outside B targets. Partition the ground set
into blocks and specify allowed orders inside each block. All
interleavings respecting the local rules are allowed. Let b be the
largest number of target winners in any allowed greedy scan.

**Theorem.** Visit whole blocks in uniformly random order. At each
block contract the blocks already visited and use an allowed local
order maximising the number of target winners in this minor. If X
counts the target winners in the resulting scan, then

    b/e ≤ E X ≤ b.

In particular, when internal orders are fixed, **one distribution**
on legal completions works simultaneously for all predictions B and
all matroids. It gives a constant-factor estimate of the worst error
of B. It may be sampled without knowing the matroid.

For [joint promotions](TREE_PEEL.md), put each chain of nested
requests in a separate block, including its own sources. Suppose
different chains use disjoint sources. Within each chain introduce
sources only when needed, processing requests in increasing order
of prerequisite inclusion. The [chain theorem](../heaps/LAMINAR_SCREEN.md)
makes this optimal in every contracted minor. Hence again a
matroid-independent distribution suffices. A single source may
occur in arbitrarily many requests. The [one-cut estimate](RECEIPT_CUT.md)
would deteriorate with this degree. It has the different advantage
of using just a single rank query per trial.

All expectations here can be enumerated for free if the internal
information is already known. We charge separately for obtaining it.

When predictions are prefixes in each block, the
[best whole-block permutation](INTERVAL_BARRIER.md) attains b exactly.

## Contracting one prefix pays for all remaining blocks

Fix an optimal interleaving Q attaining b. Write G for its greedy
basis. Let C be the union of a prefix of whole blocks and gᵢ(C)
the best local target count for a remaining block i after contracting C.

    Σ_{i remaining} gᵢ(C) ≥ b + |B ∩ G ∩ C| − r(C).             (1)

Indeed run Q on the remaining labels after contracting C. Every
winner still wins in Q on the whole instance because its predecessors
only shrink on undoing the contraction. The residual rank is r−r(C).
At most r−b−|B ∩ G ∩ C| of those seats can go to members of B.
Each residual target winner also wins if we delete all remaining
blocks but its own, keeping Q's order inside. Sum over blocks.

This is why we need no bound on the number of neighbours of a block.
The price of a prefix is paid once for all choices of the next block.

## Averaging

With m blocks let aₖ be the expected number of target winners in
the first k blocks. Their union C is uniform over k-block subsets.
Each label has probability k/m of appearing, regardless of block size.
Since these blocks take r(C) seats and B has r labels,

    E r(C) ≤ aₖ + (k/m)r,      E |B ∩ G ∩ C| = (k/m)(r−b).

The next block is uniform among the m−k remaining. Thus (1) gives

    aₖ₊₁ − aₖ ≥ b/m − aₖ/(m−k).                              (2)

For k < m−1 divide by m−k−1 and telescope to get

    aₖ ≥ b (m−k)/m Σ_{j=m−k}^{m−1} 1/j          (0 ≤ k < m).

Pad with arbitrarily many empty blocks. This leaves the final
expectation unchanged since the relative order of real blocks
remains uniform and the local optimum count depends only on the
preceding union. Take (m−k)/m tending to 1/e. The harmonic sum
tends to one, and X dominates every prefix count.

[Lean](../../LinearMatroid/BlockOrder.lean) checks (1) for Q's own local
orders, the arithmetic step in (2), and a finite 1/3 bound from
(2). Scale a by m and clear expectation denominators for the latter.
With m divisible by 6⁶, six successive segments each retaining
5/6 of the remaining blocks give at least (5/6)⁶ b > b/3.
The probability argument, padding and limit are written proofs.

## A half would be false

Even singleton blocks suffice. Take vertices 0 through h, the path
from 0 to h as B, and a separate spoke from 0 to each other vertex,
including a parallel copy of the first path edge. Either set is a
spanning tree. Thus b=h. Assign independent uniform [0,1] times to
realise a uniform edge order.

Condition on the time t of a spoke to vertex i. It wins exactly
when i's earlier path component misses vertex 0 and has no other
earlier spoke. In the bulk, the lengths of the component to the left
and right tend to independent geometric counts of consecutive early
edges. Each side contributes a factor

    Σ_{k≥0} (1−t)t^k (1−t)^k = (1−t)/(1−t+t²).

For fixed t < 1 the probability of reaching a boundary is at most
t^i + t^(h−i), averaging to zero. Integrating the bounded probabilities
therefore gives

    lim E X/h = ∫₀¹ [(1−t)/(1−t+t²)]² dt
              = 4π/(9√3) − 1/3 ≈ 0.4728.

At h=3 exactly 1,068 spoke wins occur across 720 permutations.
The optimal universal constant between 1/e and this limiting example
is open here.

## What this gives a comparison algorithm

Suppose local orders are known. Let pₓ be the winning probability
under the whole-block experiment, and choose the r largest pₓ as
the prediction. Its worst-case error is at most e times the optimal
worst-case expected error of *any* randomised r-set prediction using
only this information. Indeed it minimises mean error under this
distribution, and the theorem converts that mean to a worst case.
For a different test let V = Σ pₓ(1−pₓ). The top-r prediction has
mean error at most V by comparison with an independent sample.
The diameter of all possible answers is between V and 2eV by
sampling twice and the triangle inequality.

This does not remove the [connectivity obstruction](../cuts/LOCAL_CUT.md).
It supplies an explicit distribution exposing it even when many
interleavings are possible. In particular a small V on every minor
after a cheap preparation would suffice for [repair](../repair/PREDICT.md)
provided the true order remains among the allowed interleavings.
Previously learned cross-block comparisons may be ignored, with a
possible cost in V. The argument does not cover arbitrary shared
prerequisites across blocks.

Run `python3 -B scripts/check_block_order.py` for exact dynamic programming
over interleavings and enumeration of block permutations on 1,000
small binary instances, including dependent predictions.
