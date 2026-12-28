# Exponential comparison graphs are sometimes necessary

[Stopping early](ROUTE_TOLL.md) gives n · 2^O(√log₂(2H)) expected
comparisons for sparse matching and linkage networks, H = 1 + log* n.
This permits exponential growth and unbounded degrees.

The [increasing-radius algorithm](../repair/RADIUS_REPAIR.md) makes predictions
by learning the directions of a public graph. Does a better choice
of graph remove its growth assumption?

**No, even with three slots per job and two jobs per slot.** A single
family works at every integer scale t from 128 to h = Θ(log n).
To obtain O(n/t) bit errors with a sufficiently small constant, the
graph must have n · 2^Ω(t) edges. This holds even after a small
linear budget of adaptive comparisons. The same phenomenon occurs
for ordinary spanning trees on simple graphs of maximum degree three.

Both families admit unrestricted expected linear optimisation.
The obstruction is specifically to concentrating the adaptation
before one graph whose **directions alone** supply the remaining
weight information. It does not lower-bound the cost of learning a
large graph by other means.

## A precise experiment

Fix h ≥ 128. At any one scale 128 ≤ t ≤ h there is a distribution
on strict orders with the following property. Allow

1. up to n/2048 adaptive binary comparisons,
2. an arbitrary graph of at most n · 2^(t/4) pairs, chosen from the
   first transcript, with all its directions returned for free,
3. even disclosure of the hidden routing described below.

Every algorithm, including a randomised one, has expected symmetric
difference at least n/(100t) from the minimum basis. Its prediction
may be any set. The graph need not be local or metric. The scale
and input distribution may be known in advance. To cover a larger
constant C in a target Cn/r, apply the result at t = floor(r/(200C))
when in range. This rules out every subexponential graph bound
n · 2^o(r) in that regime.

## A network with selectable paths

Use W = 2^h wires indexed by h-bit words at each layer 0 through h.
Each site consists of an input, middle and output vertex joined in
that order by two internal edges. Between layers i and i+1 connect
each output to both inputs whose words agree except possibly at
bit i. This is a row of W/2 independent two-by-two switches.
Each site also has a private port at its middle vertex.

* **Matching model.** The vertices are jobs. Each edge is a slot
  available at either endpoint. A port is a slot available just to
  its own job. A basis covers every job. Indeed within each site the
  two internal edges and the port already suffice. The slot count
  is (5h+3)W.
* **Graphic model.** Instead of a private slot connect each middle
  vertex by an edge to its own vertex of one extra path running
  through all (h+1)W sites in any fixed order. This makes a simple
  subcubic graph with n = (6h+4)W−1 edges. Use its cycle matroid.

Partition the layers into q = floor((h+1)/(t+1)) complete consecutive
groups of t+1 layers, then fewer than t+1 leftover layers. In each
group set every switch independently and fairly to straight or
crossed. Keep the two corresponding edges. These choices give K = qW
vertex-disjoint paths through the sites, with internal edges included.
In particular

    n ≤ 6(h+1)W ≤ 12(t+1)K ≤ 16tK.

The last inequality uses t ≥ 3. No switches between groups are used.

## Turning one routing into K independent bits

Start the weight order with all internal edges and kept switch edges.
Also put the entire extra path first in the graphic case. Give each
leftover site its port in this prefix too. Order each part by public
ID. For each routed path, present its two end-site ports consecutively
in independent fair order. Use group then input wire to order these
pairs. Put all remaining labels last in public order.

In the matching model a path of v jobs uses v−1 distinct edge slots.
Either port completes it by assigning the port to its own vertex and
each edge away from that root. Both ports cannot fit, by counting
jobs. The components are disjoint on these labels. In the graphic
case the path backbone is contracted, so the two ports become parallel
edges to the same hub. In both models every prefix label wins, the
first port in every pair wins, and this already fills the rank.
Thus each hidden bit flips two membership decisions and changes
**only one pairwise comparison**. Equivalently a suitable minor for
each routing is the direct sum of K rank-one pairs.

## How many routes can one graph see?

Prescribing the two endpoints of a valid path fixes its whole route.
Only one stage can change a given bit. At that stage the bit must
be set to its final value, and all other bits stay fixed. Thus each
path prescribes t switch settings. If s distinct endpoint pairs can
coexist, at most two paths use any switch. Their joint probability
is at most 2^(−st/2). Inconsistent requests have probability zero.
This argument uses independent switch bits, not independence of paths.

Fix private coins. At each leaf of the first comparison tree, combine
the pairs queried en route and the graph selected there, obtaining
at most M = 2n · 2^(t/4) pairs. Regard this as a fixed set under the
**original** routing distribution. For s = K/2, the chance it contains
at least s routed pairs is at most

    binom(floor M,s) 2^(−st/2)
      ≤ (64 e t · 2^(−t/4))^s ≤ 2^(−st/8).

Here n/s ≤ 32t and log₂(64 e t) ≤ t/8 for t ≥ 128. Take a union
bound over at most 2^(n/2048) leaves. Since st/8 ≥ n/256 the
probability that any leaf covers half the pairs is at most
2^(−7n/2048). No conditioning on selecting that leaf was used.

Otherwise for this routing every transcript leaves more than K/2
unseen bits. Conditional on the routing and the actual transcript,
each unseen coin is still fair. Flipping it preserves the entire
adaptive history, hence also the graph and its replies. Any output
therefore incurs one expected wrong membership per unseen pair.
Averaging gives at least K/4 ≥ n/(64t), proving the claimed weaker
constant, also after averaging over private randomness.

## How to escape

On this distribution alone, compare every switch edge with one
fixed paired port. This reveals the entire routing because kept
edges precede every pair and unused edges follow all pairs. Then
compare the K actual pairs. The first stage costs O(n) and chooses
a graph of only O(n/t) edges. Linear information for choosing the
pairs is both sufficient and, for small graphs, necessary here.

For unrestricted weights the matching family is also easy. Its slot
matroid is represented over a rational function field by putting
independent indeterminates at eligible job-slot incidences. A square
minor is nonzero precisely when its determinant contains a matching
monomial, since distinct matchings give distinct monomials. Each
column has at most two entries. Apply the [frame algorithm](../structure/MINORS.md).
The graphic family has the usual signed incidence representation.

This identifies a quantitative obstruction to using the radius
theorem on general bounded-degree networks. It suggests studying
graphs selected **after a linear preparation**, with that preparation
reused through the minor recursion. The first-stage comparisons in
the experiment are deliberately insufficient to identify the routes.

## Verification

[Lean](../../LinearMatroid/Butterfly.lean) checks the unique intermediate
word, path incidence bound, the two endpoint decisions and the
arithmetic of the union bound. [Finite checks](../../scripts/check_butterfly.py)
enumerate small switch configurations, verify route probabilities,
and compare both basis constructions against independent greedy
oracles. The full distributional proof is written mathematics.
