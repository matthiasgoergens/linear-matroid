# Finding the splits from a forest of threshold partners

[Anchored search](ANCHORED_FOREST.md) charges only components touching
an adaptive request and missing every supplied address.

[Comparing frequent partners](../rivals/PIVOTAL_TREE.md) pays for the edges
of a graph in every slice of a recursion. Which slice contains a
label can itself be expensive to learn. Here we use the graphs to
pay for learning the slices. The solver gets only the matroid and
the comparison oracle.

## A fixed graph first

Let G be **any known graph** on the n labels with O(n) edges.
Bisect the true order by count, giving the early half the extra
label. Repeat to depth H = ⌈log₂ n⌉, allowing empty children.
Let c_d count connected components at depth d, summing over the
graphs induced inside each piece. Count isolated vertices.

**Theorem.** One deterministic algorithm sorts the labels using

    O(n + ∑_{0 ≤ d < H} c_d)

comparisons on every order. The algorithm need not know the c_d.
For example, if each size-m interval in this tree induces O(m^α)
components for some fixed α < 1, sorting takes linear comparisons.

Here is the trick. An edge whose ends first go to different children
at depth s connects two labels inside the same piece at levels
0 through s. Give it weight s+1. In a **maximum spanning forest**
F, the edges of weight at least d+1 span exactly the components
counted by c_d. Indeed descending Kruskal exhausts those edges first.

Describe which edges belong to F with one bit per graph edge.
For each chosen edge announce its split depth s by sending H−1−s
ones and a zero. Now decode top down. In the forest inside a piece,
one child bit for a root determines all other child bits in that
component. Along an edge flip the bit if and only if it splits now.
The root bits cost ∑ c_d in total. The split announcements cost

    ∑_{e ∈ F} (H−sₑ) = |F|(H+1) − ∑_d(n−c_d) ≤ n + ∑_d c_d.

Every bit needed to decode the order has been paid for. The
[weighted insertion algorithm](FORECAST_CODE.md#2-use-the-code-without-receiving-it)
turns the description into comparisons. In brief, assign each
permutation its code mass, then insert labels in public order.
A weighted median insertion slot can be tested by two comparisons.
Each failed probe at least halves the remaining mass. There is at
most one successful probe per insertion. Unweighted compilation
can be enormous.

For matroids, take G to consist of all pairs with root threshold
probability at least a fixed τ. Row mass at most one gives sparsity.
As a simple example take the graphic matroid of a fan, with spokes
s₀,...,sₖ and path edges eᵢ joining the outer vertices i−1 and i.
Use identical shifts. Consecutive labels in

    s₀, e₁, s₁, e₂, s₂, ..., eₖ, sₖ

have q at least 1/12. At time t in [0,1] require the third edge
of their triangle present and the at most two other path edges
touching its outer vertices absent. This leaves the pair parallel
and nonloop after contraction and integrates to at least
∫ t(1−t)² dt = 1/12. Thus for orders in which each dyadic piece
is a bounded union of runs of this list, the algorithm pays linear
comparisons. This is an order-sensitive sorting result. The fan
itself has easy MST algorithms on all orders.

## Let the graph change and use all probability scales

Use [pivotal probabilities](../rivals/PIVOTAL_GRAPH.md) with fixed inherited
rational shifts. At depth d a piece has its usual matroid, contracting
all earlier pieces and restricting to this one. For a pair e still
together let q_d(e) be its probability there. Write sₑ for the
depth at which it splits as above. Assign the pair the integer weight

    Lₑ = max(0, max_{0 ≤ d ≤ sₑ} (sₑ+1−d−⌈log₂(1/q_d(e))⌉)).

A zero probability contributes no option. A late appearance costs
one unit per elapsed level, and small probabilities carry a logarithmic
price. For each k = 1,...,H let b_k count components on all labels
using just pairs with Lₑ ≥ k. Set B = ∑ₖ b_k.

**Theorem.** One deterministic algorithm sorts, hence finds a minimum
basis, in O(n+B) comparisons on every order. It receives no split
information and does not know the graph weights L. In particular
the bound is linear whenever the average deficit H−L on a spanning
tree is bounded. The components formulation handles disconnected
graphs too. A fixed graph of frequent partners gives the preceding
bound up to a constant times n, since the logarithmic price on
each of at most n selected edges is bounded.

### Advertising an edge without knowing the future

At a node, offer each pair of positive probability at scale
j = ⌈log₂(1/q)⌉ if this is a new smallest j for that pair. Ignore
j ≥ H. Both encoder and decoder know the offers once they have
recovered the sets at this depth. Process offers in public order.
The same pair cannot first reach a scale in two different branches.
By the [whole-tree theorem](../rivals/PIVOTAL_TREE.md) the number of offers at
scale j is O(n 2^(4j)), uniformly over orders. This is where a bound
on edges cut while frequent would have been insufficient.

Use independent binary decisions with probability 2^(−1−5j) for
accepting each offer. These are code probabilities, with no random
coins needed by the comparison algorithm. Declining every unused
offer has total negative log probability at most

    O(∑_{j≥0} n 2^(4j) 2^(−1−5j)) = O(n),

using −log₂(1−x) ≤ 3x for x ≤ 1/2. This avoids rounding a fractional
price up to one bit at each rejection. At an accepted offer send
the unary split announcement as before. At every node use all
accepted edges still together to propagate root bits. Invalid
descriptions can be rejected. The product of decision probabilities
and fair-bit probabilities gives a subprobability on the orders,
since the procedure decodes uniquely and terminates at depth H.
In particular the order need not be known to choose the probabilities.

### Choosing which offers to accept

The encoder uses a maximum spanning forest F of positive L edges.
For each chosen edge take just one offer attaining its weight.
An earlier appearance at the same or better scale would only
improve the weight, so an attaining offer exists. We now have

    ∑_{e ∈ F} Lₑ = ∑ₖ(n−b_k) = nH−B.

Write ℓₑ = sₑ+1−dₑ for the number of levels at which the accepted
edge is used. The active edges form a forest at each step since
they all belong to F. Thus the number of root bits is exactly

    nH − ∑ ℓₑ = B − ∑ jₑ.

In particular ∑ jₑ ≤ B, so the accepted decisions cost at most
n+5B bits of surprise. The unary announcements cost at most
∑(H+1−ℓₑ) ≤ n+B. This proves the theorem by the same weighted
insertion argument. Including a uniform permutation code at half
mass gives the usual O(n log n) fallback on arbitrary inputs.

## A second bound for rapidly changing graphs

Fix τ > 0. At each node keep every pair that has ever reached
probability τ on that path and is still internal. Let a_d count
the components at depth d of these cumulative graphs. Then

    O_τ(n log₂(H+1) + ∑_d a_d)

deterministic comparisons also suffice. At each first appearance
send the split depth in ⌈log₂(H+1)⌉ bits. The number of appearances
is O_τ(n). Decode child bits using a public spanning forest of
the cumulative graph inside each piece. Previously announced edges
still internal have known split depths. This version can use new
connections after old ones disappear, without requiring one globally
acyclic choice. Give each of the codes constant prior mass to obtain
their minimum up to constant factors.

## A distance test that can ignore the losers

There is also a simple test without dyadic alignment. Use any known
symmetric nonnegative weights w with row sums at most one, for
example root q. For any subset S let pos be the rank **within S**
in the unknown order. Give an edge xy inside S cost

    log₂((1 + |pos(x)−pos(y)|) / wₓᵧ),

infinite at zero weight. If some spanning tree on S has total
cost O(n), the sorted list of S has an O(n)-bit description. Neither
S nor its tree is supplied. Send the membership mask, a root and
its position, then each nonroot's parent and signed position
difference in public label order. Encode the parent at x with a
prefix code of lengths ⌈log₂(1/wₓᵧ)⌉, possible by the row sum.
Use a sign and a self-delimiting binary integer for the difference.
The decoder recovers positions by summing the differences on paths
from the root. Empty and singleton sets only need the mask.

For S the whole ground set this again gives deterministic linear
sorting. More usefully, take S to be only the winners, the losers,
or the errors of a public reference prediction. One can even choose
w after seeing S if it is a fixed function of the transmitted mask
and public data. For example, encode another mask and use threshold
partners after contracting that set and restricting to the surviving
labels of interest. The decoder has the masks before reading any
parent codes. This flexibility also applies to the adaptive forest
description above on a matroid specified by the masks.

For any fixed linear description budget, enumerate all valid decoded
lists. There are at most exponentially many. The [hidden subsequence
algorithm](../lower-bounds/HIDDEN_CHAIN.md) gives a certified sorted subsequence
missing at most εn labels of any correct list in expectation, using
expected linear comparisons. This makes a full basis prediction
with at most 2εn expected bit errors when the list covers all errors
of the reference. Use the empty reference for winners and the full
one for losers. Thus such a distance bound on every recursive minor
suffices for [exact expected linear optimisation](../repair/SQUARE_REPAIR.md).
The mask is advice inside a counting proof. It is never provided to
the solver. No claim is made that the distance test holds for all
matroids.

## Limits and checks

A direct sum of private pairs can have a factorial number of block
orders with the same answer. This theorem pays for learning the
whole order, so the bounds need not be linear on such easy instances.
For optimisation one may instead use the [bracket theorem](BRACKET.md)
to stop at recognised cheap interval minors. The same code works on
the visited nodes with one stop bit each and announcements of
"never split" allowed. Count a selected edge only through the last
visited internal node containing it. The full-tree formula for B
above applies to singleton termination.

[Lean](../../LinearMatroid/PartnerCode.lean) proves unique decoding of a
guided split, its bit count, and the forest accounting inequality
including the 1+5j prices of accepted offers, given the lifetime
and maximum forest identities. The graph selection, probability budget
and comparison compilation are mathematical proofs.
[Exact tests](../../scripts/check_partner_code.py) run the adaptive encoder and a
separate decoding pass given only the decision stream and matroid.
They check the component sum, recovery and total code mass over all
orders of Vámos and five small binary examples.
