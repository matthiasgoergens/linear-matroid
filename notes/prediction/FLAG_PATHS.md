# A flag can miss almost every winner in an orderly way

[Moving thresholds](BLOCK_TRAILS.md) extend the path argument to arbitrary blocks.

Fix a loopless rank r matroid, r positive, with n labels. Minimise
with public tie breaking. Take a maximal chain of flats from the
empty set to the ground set. Call the r successive differences
layers. Pick the cheapest label bᵢ in each layer to form B.
It is a basis since each pick raises rank over all previous layers.
Write G for the true optimum and k for the number of layers G misses.

**Path theorem.** Both B − G and G − B are unions of at most k
subsequences of strictly decreasing weight in layer order. Each
subsequence uses at most one label per layer. The paths are hidden.

**Prediction theorem.** Given an upper bound K ≥ max(1,k) and
0 < δ ≤ 1/2, we can deterministically find a basis missing at most
δr winners using

    O(n + r log₂(2K/δ))

comparisons. All the logarithmic overhead is on the rank. The algorithm
also certifies some winners individually. It does not need to know
which layers G misses. The prediction theorem only needs the two
subsequence covers, so B can instead be any known basis with public
layouts on B and its complement satisfying those covers.

## Why mistakes come in paths

Use the public order p of layers, with bᵢ first inside each layer and
the rest in arbitrary order. Its greedy basis is B. Match the errors
bijectively by inversions between p and the true order q, using
[the inversion matching](../../LinearMatroid/InversionMatch.lean).
For completeness, sweep the q prefix against the p prefix. Each
p winner has a first q step at which adding that winner to the union
of its strict p prefix and the q prefix ceases to increase rank.
Pair it to the label of that step. The unit drop of this marginal
rank is symmetric by subtracting the four corner ranks, giving the
inverse map on q winners. Each nonidentity arrow goes forward in p
and backward in q, since otherwise one of the labels is already
present before the drop. Follow arrows through common winners to
obtain the matching on the two differences.

Draw a matched pair bᵢ → x as an arrow from i to the layer j of x.
Then i < j, since x is cheaper than bᵢ. Outdegree is at most one.
If i has an outgoing arrow but no incoming arrow it is empty of G.
Indeed any winner there would differ from bᵢ and receive an arrow.
Trace each arrow backwards to any such source. Arrows from the same
source lie on a single forward walk, even if walks merge. Consecutive
arrows satisfy

    w(bᵢ) > w(x) > w(bⱼ) > w(next target).

This proves both covers together. [FlagPaths.colour](../../LinearMatroid/FlagPaths.lean)
proves the colouring in Lean assuming the layer order has at most one
greedy winner per layer and that winner is cheapest there. The
comparison bounds below are written proofs.

For example over the binary field let bᵢ be the ith unit vector and
add xᵢ = bᵢ + bᵢ₋₁ for i ≥ 2. Use the coordinate flag. In order

    bᵣ, xᵣ, bᵣ₋₁, xᵣ₋₁, …, b₂, x₂, b₁

greedy takes bᵣ and every x. After each x the next unit vector is
already spanned. Thus k = 1 but B misses r−1 winners.

There is a shortcut for constant k. In any true price prefix P,
B already has a cheap member for each layer hit by G ∩ P. The
total excess beyond one winner per occupied layer is k. Hence
r(P) − |B ∩ P| ≤ k and [prefix repair](../repair/PREFIX_REPAIR.md)
is exact in expected O(n(1+k)) comparisons. This shortcut uses the
flag, whereas the prediction algorithm below only uses the covers.

## Sort a subset of the reference, then contract the rest

Reverse both layouts so the hidden subsequences are increasing.
Use the [quantitative chain join](../trees/PRICE_BRIDGE.md#1-a-quantitative-chain-join)
on B padded to power-of-two size M < 2r with known dummy extremes.
Set η = δ/(4K). In O(r log₂(2/η)) comparisons each increasing
subsequence becomes a certified chain after at most ηM omissions.
This holds simultaneously, without being given the subsequences.

Peel disjoint certified chains of length at least ηM until none
remain. Merge them by balanced merging and remove dummies to get a
single sorted C ⊆ B. There were at most 1/η chains. Each hidden
subsequence has fewer than ηM further omissions since its remaining
certified part is still a chain in the original transcript restricted
to the remaining labels. Thus for P = B − C we have |P − G| ≤ δr.

Contract P and find the **ordered** greedy basis F of M/P.
Every free winner is a true winner by diminishing returns, so

    F ⊆ G,    |F| = |C|,    |G − (P ∪ F)| = |P − G|.

Why is this sorted solve affordable? Use the [ordered-answer code
theorem](../general/SPAN_FORECAST.md). Encode the mask of F in n
bits. Its members from B are already ordered in C. Colour the
others with K colours according to the second cover, possible
because F − B ⊆ G − B. Transmit the colours in public label order
and the interleaving word of the K lists and C in answer order.
Each list is read in its known layout. These two strings cost at
most 2r ceil(log₂(K+1)) bits. Choose the first valid encoding and
reserve an escape bit for arbitrary orders. The code theorem gives
the claimed comparison bound. The encoder sees the answer, the
algorithm receives no advice. In fact any short code for ordered
subsets of the outside winners can replace the second cover.

## Exact recovery and the remaining question

Let L ≥ 2 upper bound the expected exact comparison rate on all
minors, for instance O(H log₂(2H)) with H = 1 + log* n by
[future trees](../general/FUTURE_TREES.md). Take δ = 1/L² and
use [one-shot repair](../repair/SAMPLE_POTENTIAL.md) on the result.
The Hamming error is at most 2δr, so the repair costs expected
O(n + δr L(1 + log₂ L)) = O(n). The total is

    O(n + r log₂(2K) + r log₂ L).

Even K need not be supplied. Guess log₂ K starting at
ceil(n/r + log₂ L), doubling the exponent each trial. Cap each
complete attempt including repair at a sufficiently large constant
times n plus r times that exponent, using fresh coins. Every
completion is exact even below the right guess. Once adequate,
each attempt times out with probability at most 1/4 by Markov,
while budgets double at most. Both the initial sum and the expected
tail are of the claimed order with K = max(1,k).

For the [split game](SPLIT_GAME.md) at b = 1, δ = 1/64 already
suffices. Put the predicted basis first and give singleton blocks.
There are at most 2δr mistakes, leaving reward at least n−1−r/2
before comparison costs (use n ≥ 3). Thus it would suffice on every
minor to find, in O(n) comparisons, a reference and two layouts
with log₂(2K) = O(n/r). A flag alone is too restrictive. In the
uniform matroid of rank n/2 the first r−1 layers are singletons,
and a fixed flag misses about half of them on average under a
uniform order. The open step is to construct useful layouts cheaply
or win the game some other way on the orders where they fail.
