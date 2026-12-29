# A sharp tradeoff for lists allowed to use every true direction

[Packet clocks](PACKET_CLOCKS.md) give a matching upper bound for
arbitrary bipartite graphs throughout the volume range.

The [alternating completion obstruction](../lower-bounds/DUAL_BARRIER.md) limited
how one could infer directions. Here we drop that restriction
entirely. Even an encoder seeing the order and the matching for
free cannot always make both the lists and their description linear.

## Statement

A list is a sequence of distinct labels, with roles winner or loser
given by a fixed optimum G. Every winner **before** a loser in the
list must actually be cheaper than that loser. No other directions
are required. Such a list covers those forward pairs. The lists
within one family may overlap arbitrarily. Volume counts occurrences.
This is the list model of [online merges](ONLINE_MERGE.md).

There are binary matroids on n = 2N elements with a fixed optimum
across a family of orders, and h = Θ(log* n), with the following
property. Fix any constant α > 0 up to one. A public menu must
supply, for each order and each perfect matching of its exchange
graph at G, some valid family covering at least αN matched pairs.
The chosen entry can depend on both. Write s for the maximum volume.

**For 2N ≤ s = o(Nh), the optimal menu costs**

    Θ_α(N log₂(Nh/s)) bits.

In particular linear volume needs Ω(n log(log* n)) bits, and
O(n) bits require Ω(n log* n) volume. Volume N(h+1) suffices
with no bits at all. By monotonicity the linear-volume lower bound
holds also below 2N. The lower bound even allows a different
comparison preparation on each input if its transcript is counted
in the bits.

This rules out a general proof that simply supplies a short family
of short lists for every matching. It leaves open using properties
of the actual posterior reports, or choosing a favourable matching
when many are available. Neither the optimal basis nor the cost of
finding it varies in this experiment. The graph of *all* truthful
directions has a one-list solution if one sends the full order.

## The construction

Use h levels in a rooted tree. Nodes at each depth have the same
number of children. Build upwards from the leaves. If each child
has u leaves, use

    B = 2^(2 h^6 u),       R = 2 B h^4 children,       t = R u leaves.

This gives h = Θ(log* n). Indeed each step at least exponentiates.
The first gives 2^O(h^6) leaves, and subsequently u ≥ h and
Ru ≤ 2^(2^u) for large h. The final factor 2h in n adds at most
one further exponential.

At each node v place tᵥ distinct winners, where tᵥ counts its
leaves. At each leaf place h distinct losers. With L leaves in
total, each side has N = hL labels. A winner at v is adjacent to
every loser below v, including at v itself. Use identity columns
for the winners and neighbourhood vectors for the losers over
the binary field. The fundamental exchanges are exactly these
edges.

Randomly permute the children independently at each internal node.
Traverse in preorder, listing a node's winners on arrival and a
leaf's losers after its winners. Keep local label orders fixed.
Every winner is cheaper than all adjacent losers, so G is optimal.
Each child subtree is a contiguous interval of weights.

Independently, each winner chooses a uniform adjacent loser.
The event of a perfect matching has probability at least exp(−2N).
At each node require that its tᵥ winners choose distinct leaves.
This costs a factor tᵥ!/tᵥ^tᵥ ≥ exp(−tᵥ). Each leaf then receives h
independent uniform choices among h labels. Require distinct choices
there too. Multiply the bounds. Conditioning does not affect the
sibling permutations.

## When a list has to disclose a sibling order

Fix a family before drawing anything. In one list call a child of
v active if the list contains a forward graph pair with both ends
in that child subtree. This test uses only labels, positions and
the fixed graph. It does **not** require that the pair is matched.

Pick one such pair per active child by a fixed rule. The order
of their winners in the list forces the permutation of those
children relative to one another. Indeed the earlier winner also
precedes the later winner's loser. Validity puts the entire earlier
child first, since child weight intervals are disjoint.

Call v bad if some list activates k children with k h^4 > R.
Choose one witnessing list per bad node. Validity costs at least
h² tᵥ bits at v, since

    k! ≥ (2B)! ≥ B^B = 2^(h² tᵥ).

These restrictions concern independent permutations at different
nodes, even if the same list witnesses all of them. If the sum of
tᵥ over bad nodes is at least N/h, the family is valid with
probability at most 2^(−hN). So assume the bad nodes have smaller
total mass. Their winners contribute at most N/h hits.

## A family with few bad nodes has few chances to hit

Count distinct winners whose random choice is covered. These are
independent indicators before conditioning. To bound their mean,
overcount by adding the probabilities of forward graph pairs
across lists. Each pair from a node with t leaves weighs 1/(ht).
Handle only good nodes now. Leaves are good by convention.

For a particular list at v, call it sparse there if it contains
fewer than t losers below v. Each winner occurrence at such a node
contributes at most 1/h. This costs at most s/h.

For the remaining, dense incidences, fix one loser occurrence x.
Look at the ancestor nodes with a dense list at which a local
winner precedes x in this list. Each node contributes at most
t/(ht) = 1/h. Charge the deepest such node to x, costing at most
s/h in total.

At every other such node the child containing x is active. Indeed
the deeper winner together with x witnesses this. For a good node
with k active children, at most

    k h u ≤ t / h³

loser occurrences in this list can lie in active children. This
uses distinct labels within each list. Sum t over dense list-node
incidences. At one depth it is at most s by density and disjoint
subtrees, hence at most hs overall. So the extra incidences cost
at most s/h³ after multiplying by 1/h.

The mean number of distinct hits is therefore at most

    μ ≤ N/h + 2s/h + s/h³ ≤ 4s/h.

For s = o(Nh) the probability of αN hits is at most
(eμ/(αN))^(αN) by the exponential moment bound. Combining both
cases and conditioning on a perfect matching, each menu entry
succeeds with probability at most

    exp(2N) [2^(−hN) + (4es/(αNh))^(αN)].

A union bound proves the stated lower bound. In particular the
proof never guesses which occurrences witness the matched pairs.
That is what permits the volume tradeoff.

## Matching upper bound

Partition the h depths into consecutive groups of at most
b = floor(s/N)−1 depths. For each loser send the group of its
matched winner. Make one list per node, with its winners first
and then every descendant loser naming the group of that node's
depth. Each loser appears at most b times and each winner once.
All forward pairs are genuine exchange edges. This covers the
entire matching in volume at most s using at most

    N ceil(log₂ ceil(h/b))

bits. At b = h the lists work for all matchings simultaneously.

## Consequences and scope

A comparison transcript of depth O(n) can choose at most 2^O(n)
entries. Giving it another O(n) hidden bits, even after showing
the encoder the matching, still cannot guarantee linear volume.
The same distribution rules out simultaneously O(n) **expected**
bits and volume with constant success probability. Truncate both
at sufficiently large constant multiples of n by Markov's inequality
and fix independent public coins. The resulting short entries have
vanishing success probability by the displayed bound.

The construction changes the tree and the distribution of orders
from the fixed binary-tree examples. The earlier restrictions on
completion give a larger logarithmic penalty there. This result
instead allows arbitrary true directions. It says nothing about
how often the sampled matching is mutual or nonnested in the
sequential experiment.

[SiblingOrder.lean](../../LinearMatroid/SiblingOrder.lean) checks the
forced order of active siblings, the deepest-incidence count, the
good-node charge and the factorial loss. The tree construction,
probability calculation and asymptotic conclusions are written
arguments.

**Update.** [Chronological group forecasts](GROUP_FORECAST.md)
bypass this tradeoff in the sequential experiment on this entire
family. The decoder charges once per node-leaf link and handles
even overlapping uses of the same earlier endpoint.

[One forest for truthful lists](FOREST_LISTS.md) gives the matching
worst-case menu bound at linear volume and reduces the deterministic
nesting cost to O(n log₂(2+log* n)) at fixed accuracy.
