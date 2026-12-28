# Why a menu prepared by global pivots can be expensive

[Menu screening](MENU_SCREEN.md) lets the *whole order* determine the
best partition tree, and even the two reference bases at each node.
Could we always supply a cheap menu after finding some global quantiles?

**No, even with some local comparisons thrown in.** For arbitrarily
large n there are binary matroids as in [the pivot construction](../structure/PIVOT_LOAD.md)
and an absolute c > 0 with the following property. Allow c√n global
pivots and cn additional ordinary comparisons, arbitrarily interleaved.
Prepare any menu satisfying (1) of the screening note. On some fixed
order, with probability 1 − exp(−Ω(n)) over the preparation coins,
*every* binary partition tree to singletons in that menu satisfies

    Σ (hᵢ³ + sᵢ) = Ω(n log log n).

For trees balanced with any fixed balance constant the bound is
Ω(n log n). These lower bounds also apply to the sharper benchmark
there, since D ≥ h ≥ 1 and e ≥ τ ≥ s. They concern the sufficient
cost formula. They give **no comparison lower bound** for running the
screen or solving the matroid. In fact these orders admit a linear
expected comparison algorithm given the public packet structure.

## Two ways to be wrong

Use q packets of 2q labels, n = 2(q² + q²/16), with q a large
multiple of 64 and d = floor(√q). Use exactly the random orders and
padded representation of the pivot construction. Require its robustness
property also in the reversed dual. This is possible simultaneously.
In binary basis coordinates the dual uses the transposed square with
row and column roles interchanged. Reversing the packets restores upper
block triangular form. Choose the invertible diagonal block D so both
D and its transpose pass the deletion test there, by the same two
o(1) failure estimates before conditioning on invertibility. Apply
the padding argument to both ends by a union bound. The public orders
of the padding labels can be fixed.

Thus except for the first and last packets, a label in the final q/32
positions of its packet is spanned by its predecessors even after d
deletions. The first q/32 positions have the dual property in reverse.

For a menu entry of size m ≤ d, mark every internal primal reference
member with a plus, and every internal dual reference member with a
minus. There are at least m marks, at most two per label. A plus in
the final tail forces a primal miss. Indeed its cheaper predecessors
outside the block already span it. Every one of them is contracted
or available in the cross-only test. So the reference member loses,
and the number of such losses equals the external list size when
counting all lost rows. A minus in the initial tail forces a dual
miss by the same argument. This works for unrelated references.

## A simultaneous bound over disjoint blocks

Give away the entire permutations of packets touched by pivots, plus
the two end packets. At most q/32 + 2 packets are involved if c is
small. Together with padding they contain at most n/10 labels for
large q. To allow adaptive queries, fix **any** such set of packets
and condition on their orders alone. Fix the algorithm's coins. For
each string of ordinary comparison outcomes we can now simulate the
preparation, discarding simulations that query another packet by
pivot. Pivots return the full partition on either side and may be
specified by rank or label. All packet boundaries are public. The
simulation does not condition the remaining permutations on the
comparison string.

Consider a fixed disjoint family of entries of sizes M through d
covering at least n/2 labels, with M a large absolute constant.
At least n/2 − 2n/10 marks remain in untouched packets. Choose the
more numerous sign there. It marks L ≥ n/8 distinct labels. Write X
for the number hitting the corresponding bad tails. For any specified
subset of j marks the probability that all avoid their tails is at
most (1−1/64)^j by sampling without replacement in each packet.
Expanding the product of (1 + indicator of avoidance)/2 gives

    E 2^(−X) ≤ (1−1/128)^L ≤ exp(−n/1024).

Call a block cheap if hᵢ + sᵢ < δ mᵢ. For the whole family to be
cheap requires X ≤ δ n and Σ hᵢ ≤ δ n. The former has probability
at most 2^(δ n) exp(−n/1024). The number of families satisfying the
latter is at most

    2^(δ n) ∏_{i: mᵢ ≥ M} (1 + 2^(−hᵢ))
      ≤ 2^(δ n) exp(n/(M+1)²)

by the menu budget. This is why we count disjoint families instead
of asking for every small block to be expensive. Multiply also by
at most 2^q choices of inspected packets and 2^(cn+1) strings.
For example δ = c = 1/100000 and M = 128 suffice. With exponentially
high probability no such cheap family exists. Average over coins
and then fix an order. The event is simultaneous over all trees.

## The cost of avoiding middle sizes

In any chosen tree the maximal cheap nodes of sizes M through d
are disjoint. Mark the leaves outside their union, at least n/2.
Every node in this size range with a marked descendant pays at
least δ times its size. In a balanced tree each marked path spends
Ω(log n) steps in the range, since each child retains at least a
fixed positive fraction. This proves the balanced claim.

For arbitrary trees multiply prices h³ + s by 100000. A node larger
than d pays at least F = floor((log₂ n / 4)³) unless h < log₂ n / 4.
By (1) there are at most n^(5/4)/(d+1)² = O(n^(3/4)) such exceptional
large entries. Top them up to F for a total o(n), since a given
block occurs at most once in a tree.

Each fork now has at most M marked leaves, pays at least its marked
count, or pays at least F. For every t with M 2^t ≤ F we have

    t · marked leaves ≤ total price + M 2^t.

Induct on the tree. A small count uses t ≤ 2^t. A fork paying per
mark uses t−1 on the children when t > 0. A fork paying F uses t
on both children and pays for the extra allowance. This deterministic
step is [proved in Lean](../../LinearMatroid/MenuBarrier.lean) as
`MenuBarrier.charge`. The probabilistic construction is a written
proof. Taking t = floor(log₂(F/M)) proves the claim.

The obstruction suggests spending a genuine linear budget on
comparisons *inside* the packets. A global pivot can reveal a huge
partition while revealing nothing about the order in almost every
packet.
