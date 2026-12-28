# Two orders suffice to price a scan after nested selection

Take **any** matroid M on E and any public chain of subsets ending
in E. Put the true rank of each set as its upper quota. Run the
[nested solver](../heaps/DIRECT.md) in deterministic linear comparisons and
keep just its answer H. Break weight ties by label throughout.

We can finish exact optimisation in deterministic

    O(n log₂(2 + |H| − r(H)))

comparisons, including the first solve. The more precise cost below
can be linear even when H has linear nullity and contains linearly
many wrong labels. Only weight comparisons are charged.

## A scan for any partial order

Choose a layout σ. For its prefix Aᵢ of length i let Rᵢ be the range
(maximum minus minimum) of the number of true winners in Aᵢ over
all weight orders consistent with our initial information P.

Maintain the transcript and a sorted list of the processed labels
whose global membership is still undecided. Insert the next label by
binary search, then drop everyone whose membership is now determined.
Remember the comparisons even if their endpoints leave the list.
We can test membership by putting a label as early and as late as
possible in extensions of the current transcript and comparing its
two greedy bits. These are unweighted rank calculations.

After each insertion the unsettled prefix labels form a chain.
The [chain identity](CHAIN_RANGE.md) says the entire list can win
together in one completion and lose together in another. Thus its
length is at most Rᵢ, since new comparisons only narrow the range.
At the end Rₙ = 0. Binary search among the possible insertion gaps
costs at most

    Σ_{i=0}^{n−1} ⌈log₂(1 + Rᵢ)⌉

comparisons in total. A bounded geometric mean of 1 + Rᵢ suffices.
The list is sorted by actual weight. The layout itself need not be.

## Reading every range from two greedy runs

Keep only the tight sets of the chain, those with |H ∩ C| = r(C).
Include the empty set. Their successive differences are layers.
Write Sⱼ for the H labels in layer j and Tⱼ for the others.

As in [the laminar screen](../heaps/LAMINAR_SCREEN.md), the orders producing
H are exactly those satisfying Sⱼ before Tₖ whenever j ≤ k. Indeed
each rejection has a full quota, so its smallest finally tight quota
has already filled. Conversely those precedences suffice to reject
every outsider while accepting H.

Use the following two artificial cheap-first orders.

* σ lists S₁,T₁,S₂,T₂,… in that order, breaking internal ties freely.
* τ reads σ backwards, first taking the H labels, then reading it
  backwards again for the others.

Both satisfy the precedences. Run greedy in M on both, for free.
**At every prefix A of σ, the σ basis maximises the winner count
in A and the τ basis minimises it.** Thus two bases price the
entire scan. Neither is a prediction of the true basis.

To prove this write S = A ∩ H, T = A − H, W = H − A and
Z = E − (A ∪ H). Every S precedes every Z. Put D = E − T.
In the restriction to D at least r(H) − r(W) members of S win.
Indeed, even putting W first, those S elements that would win
over W still win in the actual restriction, since no Z can interfere.
Consequently at most r(D) − r(H) + r(W) exterior labels win there.
Restoring T can only remove exterior winners. This gives

    r(E) − r(D) + r(H) − r(W) ≤ |G ∩ A| ≤ r(A)

for every compatible greedy basis G. In τ the four blocks occur
as W,S,Z,T, attaining the lower bound by rank differences. In σ
the prefix itself attains the upper bound. In particular

    R(A) = r(A) + r(W) − r(H) + r(D) − r(E).

Equivalently this is r_M(A) + r_N(E − A) − r_M(E) for
N = (M restricted to H) ⊕ (M contracted by H). For H empty the
expression reduces to ordinary cut connectivity.

At each tight boundary r(A) = |S|. While adding an S block rank
grows by at most one per label. While adding a T block it cannot
exceed the next tight rank. Hence r(A) ≤ |S| throughout, so

    R(A) ≤ |H| − r(H) − (|W| − r(W)) − (r(E) − r(D)).

This proves the advertised bound. It also explains why dependencies
still ahead and rank already lost by deleting T can pay for a large
global nullity. The exact formula uses only sets, so one can optimise
the internal orders by subset dynamic programming without comparisons.

## A connected example with many mistakes

Take U(m,2m) followed by m groups of four, each group consisting
of two private parallel pairs. Take their direct sum and truncate
the total rank from 3m to 3m−1, with m ≥ 2. This is connected.
Every old basis is now a circuit, and any two nonparallel labels
extend to an old basis. Every layout has ordinary connectivity at
least m−1 at the cut splitting the uniform part in half, since
truncation loses at most one unit of connectivity.

Use quotas at the end of the uniform part and after each group.
Order the parts consecutively by weight, with the first pair cheaper
than the second within each group. H takes m uniform labels, both
copies of the first pair in each of the first m−1 groups and one
first-pair label in the last. Its nullity is m−1. True greedy takes
one label from each pair in the first m−1 groups, so m−1 substitutions
are necessary.

During the uniform part W still contains all m−1 duplicate pairs,
so R = 0. After j complete groups, 0 ≤ j < m, W still contains
m−1−j duplicates and deleting T removes j entire second pairs,
costing at least j−1 rank even with truncation. Hence R ≤ 1 at
group boundaries. The range changes by at most one per label in
either direction. Each group has length four, so R ≤ 3 everywhere.
The scan takes at most two comparisons per insertion.

## Scope and checks

There is no universal guarantee for a single chosen chain. For
instance, use just the root quota on a direct sum of m parallel
pairs with m even. Let H consist of both copies of half the pairs.
At the end of the H block the range is m/2, forcing a linear
stretch of large ranges regardless of internal order. This is a
limitation of the estimate. Comparing each pair directly is easy.

[Lean](../../LinearMatroid/NestedScan.lean) proves the rectangle inequality,
attainment under the three initial-segment hypotheses, the prefix
rank identity and the spread bound under the displayed rank budget.
The construction of the orders, scan accounting and example above
are mathematical proofs outside this module.
[The exhaustive check](../../scripts/check_nested_scan.py) groups all strict orders
by H for both placements of the identity in binary three-by-six
matrices with three free columns. It checks both extremisers, the
formula and nullity bound on every cut.
