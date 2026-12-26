# Routing exchange pairs through ordered prices

Can we use [online merges](ONLINE_MERGE.md) on a graph that is
far from a chain? There are two useful freedoms. We can complete
the graph using two short messages. And a label need only appear
in the list that serves its matched edge. The second freedom has
a sharp limitation even for a tree.

## Completing an arbitrary exchange graph

Take a matching of mutual off-chain exchanges in the
[sequential experiment](PRICE_CONTACTS.md), and send its two
endpoint masks Y (winners) and X (losers), without the pairing.
Keep all exchange edges E between these sides at the true optimum
G. Write a(y) and b(x) for true ranks, so a(y) < b(x) on E.

* Let f(y) be the cheapest neighbour of y.
* Let q(x) be the most expensive **label f(y)** over neighbours
  y of x. The same label can occur repeatedly.

Send only the multiplicities of each answer on X, twice. For k
pairs this takes 4k bits in unary. The first map is determined
because changing any answer to another eligible one would increase
the sum of the ranks, fixed by the counts. Now the candidate sets
for the second map are known. Use the reversed inequality.

Make a directed graph on the image of f with arcs
f(y) → q(x) for all edges y → x. Indeed

    a(y) < b(f(y)) ≤ b(q(x)) ≤ b(x).

In particular q fixes the image of f. Ignoring loops we have a
DAG. Any path from f(y) to q(x) certifies a(y) < b(x) for the
decoder, even if y and x cannot exchange. No comparison algorithm
is given these bits.

For example take yᵢ adjacent to xᵢ and, except at the end, xᵢ₊₁.
With increasing loser ranks, completion adds the whole upper
triangle. The original graph has only linearly many edges.

## Charging a choice of chain

Choose any family of chains of the reachability order, known given
the messages so far. A pair can use a chain if some vertex on it
lies between f(y) and q(x) inclusive. Give each endpoint its chain
name, without naming its partner. For each chain put each assigned
winner at the **first** position reachable from f(y), and each
assigned loser at the **last** position reaching q(x). Place winners
before losers on ties. Delete unused positions.

Each matched edge goes forward. Moreover every winner before any
loser in the same list is cheaper, by concatenating paths. This is
exactly the list hypothesis of the online merge lemma. Even a huge
menu of chains is harmless if assigning the endpoints is cheap.
There are just 2k occurrences. For any hindsight matching consisting
of nonnested edges (strict interior test only), with expected
additional prefix code length C for the assignments, we get

    (m−1) E k ≤ 9n + 36 E k + C.

Here we used 7n for G and anchor replay, two masks, 4k for the maps
and 16 per occurrence. One can always restrict to the submatching
of interest before constructing the graph.

In particular, partition the graph into chains by any public rule.
Use the chain containing f(y). Only x needs a choice, among chains
meeting the ancestors of q(x), including itself. Alternatively use
the chain of q(x) and charge y for descendant chains. The log of
the **local** number of choices, rounded up, suffices. Different
components can choose opposite rules.

## Branching trees

Suppose winners and losers are placed at nodes of a known rooted
tree, and a winner can serve any loser in its subtree with the
correct true direction. This application can use the tree directly,
without f and q. Partition the tree into paths by continuing to a
child with most labels below it, counting labels at the child.
A root path changes heavy path at most floor(log₂ n) times, since
the remaining mass at least halves at each change.

Assign each winner its own path. A matched loser names the path
of its winner by the number of path changes from the root. Place
it at the last ancestor on that path. The lists are valid just as
above. This costs O(n log log(n+2)) bits in general. More precisely,
if kⱼ matched winners are on paths at light depth j, the counts
are known from the masks. The entire assignment costs at most

    ceil(log₂(k! / ∏ kⱼ!))

bits by enumerating words with these counts. Thus bounded entropy
of the depth of a uniform matched winner suffices for O(n) bits.
For example with one winner per node of a complete binary tree
one can code distance **from the bottom** in unary instead, at
total cost O(n) even for a hindsight subset. Send ordinary tree
depth this way and use the unique ancestor at that depth.

## A sharp obstruction to this description strategy

Even allowing arbitrary overlapping Ferrers lists of total length
O(n), a menu covering a constant fraction of **every** matching
can require Ω(n log log n) bits. Lists here must respect the
given graph, or its completion above. This is a statement about
describing matchings. It does not say those matchings arise as
nonnested reports with appreciable probability.

Use a complete binary tree with h levels, L = 2^(h−1) leaves.
Put h distinct losers at each leaf. At a node with t leaves below
it put t distinct winners, adjacent to all ht losers below it.
There are N = hL winners and N losers. These really can be
exchange graphs of binary matroids. Use identity columns for
winners and the corresponding neighbourhood columns for losers,
putting all winners first.

Independently let each winner pick a uniform adjacent loser.
With probability at least exp(−2N) these choices form a perfect
matching. Indeed each node's winners can pick exactly one per
leaf with probability t!/t^t ≥ exp(−t). Conditional on all these
events the h choices at each leaf are independent uniform labels
there, distinct with probability h!/h^h ≥ exp(−h). Multiply.

Fix a list of length s. Discard winners with no outgoing list
edge. The others share its last loser and so lie on one root path.

For each loser in the list let u be the smallest subtree leaf
count of a preceding winner, ignoring losers with none. For its
incident list edges from winners of subtree size t < hu, there
are at most 1+log₂ h possible levels, each contributing at most
t/(ht) = 1/h to expected hits at that loser. For edges with
t ≥ hu, fix the winner instead. All eligible losers have u ≤ t/h,
so they lie in the largest subtree on the common path of size
at most t/h, containing at most t loser labels. Thus this winner
contributes at most 1/h on such edges. Summing gives at most
s(2+log₂ h)/h expected hits.

For a fixed family of length ≤ cN, count each winner's hit only
once. The indicators remain independent, with mean sum μ at most
cN(2+log₂ h)/h. For fixed α > 0 the probability of ≥ αN hits is
at most (eμ/(αN))^(αN) for large h, by the exponential moment
bound. This is exp(−Ω(N log h)). Conditioning on the perfect
matching event costs at most exp(2N). A union bound proves the
menu claim since log h = Θ(log log N).

To keep the obstruction after completion, give every node a
private extra loser adjacent to its local winners and a new
winner adjacent only to that loser. Match the new pairs locally.
Put all private losers before ordinary losers, after all winners.
Now f maps each winner to its node's private loser, and q maps
each ordinary loser to the latest private loser on its root path.
Every arc goes down the tree. Completion adds no ordinary
winner-to-ordinary-loser edges. The extra O(L) pairs cannot
supply a constant fraction. Restrict any list back to ordinary
labels for the counting argument. Here completion uses the full
endpoint masks. Recomputing maps on selected submatchings or
using other hidden true directions is outside this lower bound.

[PriceRoutes.lean](LinearMatroid/PriceRoutes.lean) checks decoding
from the two multiplicity vectors, fixed points, path monotonicity,
the chain direction certificate and the interval implication.
The coding applications and menu lower bound are written proofs.
