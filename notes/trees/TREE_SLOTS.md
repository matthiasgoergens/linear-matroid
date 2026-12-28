# How many prices does a tree need?

The [tree test for disagreements](TREE_PACKING.md) lets us add
arbitrary true inequalities to a list of comparisons we want.
Which extra inequalities should we add? We can eliminate that choice
entirely. It is equivalent to passing **nondecreasing prices along
paths**. A separate interval test on each cut can underestimate the
price budget by a logarithmic factor, even for a matching.

## The exact test

Number the labels by their strict true ranks, starting at one. Put
them on leaves of a public tree. A request x → y has r(x) < r(y).
A gap p separates that pair when r(x) ≤ p < r(y). We have a list
of requests, with no promise about exchanges or matroids.

**Theorem.** The following least integers k are equal.

* Complete the requests to any graph E of true inequalities. For
  each oriented edge cut require triangular length at most k. In
  any k+1 arcs xᵢ → yᵢ crossing in this direction there must be
  some xⱼ → yᵢ in E with j > i.
* Put at most k gap prices on each **directed** tree edge. For
  every request choose a price on each edge of its source-to-target
  path, nondecreasing along that path and all separating the pair.
  Each price can be used arbitrarily often.

In particular this computes exactly the maximum score of a tree
given two orders and their disagreement matching. Maximise the number
of pairs simultaneously routable. One can enumerate slot sets for
free and test each path by repeatedly taking the least available
price at least as large as the previous one, starting at r(x).
This stays no later than any feasible route. The computation is
for the scorer. No comparison algorithm gets the true ranks.

**From a completion to prices.** For the source side A of a directed
cut and x inside, find the earliest target y outside with x → y
in E. If there is one, supply the gap r(y)−1 for x on this cut.
Choose one witness arc per distinct gap and list them by increasing
gap. A later source has no edge to an earlier target by minimality.
Thus there are at most k gaps. Along a request path the source sides
increase by inclusion. The possible targets for its source shrink,
always including the requested target. The supplied gaps therefore
increase weakly and stay within the required interval.

**From prices to a completion.** Include all routable pairs. These
are true inequalities. Across a directed cut, take two routes such
that the second uses a price at most the first's. Follow the second
up to and including this cut and the first afterwards. This gives a
nondecreasing route from the second source to the first target. The
two fragments are in opposite components of a tree, so this is
exactly the required path. The source and target bounds follow from
monotonicity. Hence a triangular list must use strictly increasing
prices, giving length at most k.

[Lean](../../LinearMatroid/TreeSlots.lean) proves the equivalence as
`LinearMatroid.TreeSlots.completion`. Its only layout axiom is that
the source sides of cuts crossed by the same ordered pair are nested.
Tree cuts have this property by following the unique path. Capacity
is expressed by the absence of a strictly increasing list of k+1
available prices.

## When one price per direction works

Make a directed graph on the used oriented tree edges. Each request
links consecutive edges on its path in traversal order. On edge e
put lower bound l(e) equal to the maximum source rank of requests
using e, and upper bound u(e) equal to their minimum target rank
minus one.

The exact test at k=1 is

    l(e) ≤ u(f) whenever f is reachable from e, including e=f.

Necessity follows along paths of implications, even if every step
comes from a different request. For sufficiency give f the maximum
lower bound of any predecessor including itself. These prices are
monotone and within their bounds. Checking just e=f loses information.

For example, take three spine vertices A,B,C. Ask for a pair
from A to B with ranks 4 and 5,
one from B to C with ranks 2 and 3, and one from A to C with
ranks 1 and 6. Give each endpoint its own leaf at that vertex.
Both spine cuts separately have a common gap. The long request
would have to go from gap 4 down to gap 2. Splitting B into a
spine vertex and a branch carrying its two leaves makes the tree
subcubic, with the same obstruction.

## The sharp cost of ignoring the order along a path

Let b be the largest number of pairwise disjoint gap intervals of
requests on a single directed cut. Equivalently b is the least
number of prices per directed edge when we drop monotonicity.
Indeed, stab intervals greedily at the smallest right endpoint and
remove everything hit. The intervals supplying those endpoints
are disjoint.

On an n-leaf subcubic tree, n ≥ 2, we always have

    b ≤ k ≤ 2b ⌈log₂ n⌉.

For the upper bound split at a vertex whose removal leaves at most
half the current leaves in any component. Such a vertex exists by
walking into any side with more than half until none remains. For
two leaves use a subdivision if necessary. At each split, group
requests separated there by the direction of their first edge
incident to the separator and stab each group with at most b prices.
Propagate a chosen stabbing price constantly along each entire
request path. On any one directed edge these prices come from at
most two incoming branches at this split. Recurse on requests within
the remaining components. Each edge participates in at most one
component per depth, proving the bound. Ignore leaves of the pruned
tree that carry no label. In the two-label case one can just price
the unique path directly.

### A matching that needs logarithmically many prices

Take a spine with vertices 0,…,N, N=8^h. For each scale
L=8,64,…,N partition the spine edges into segments [a,a+L]
starting at multiples of L. For each segment put L fresh matched
pairs from leaves attached at a to leaves attached at a+L. There
are Nh pairs and n=2Nh labels. At each vertex attach its labels
by one binary branch, suppressing redundant vertices as needed.

Give every source of this segment bucket a+L and every target
bucket a. Order the labels by **decreasing** bucket, with arbitrary
ties. All requests are true. On the spine edge j → j+1 every
crossing request goes from a bucket at least j+1 to a bucket at
most j, so one gap suffices there. In an attachment at i every
outgoing source belongs to a bucket above i and every incoming
target to a bucket below i. The respective outside partners are
in bucket i. Thus b=1 on the whole layout.

Suppose a submatching is routed with k slots per direction. Replace
each used price p by the bucket q of the label of rank p. Along a
route through [a,a+L], q is **nonincreasing** and stays in [a,a+L].
On at least L/4 spine edges of this segment,

    L/4 ≤ |q−j| ≤ L.

Indeed inspect the edge at j=a+L/2. If q there is at least a+L/2
use the first quarter, otherwise the last quarter. The two local
facts about distances and scale separation are proved by `quarter`
and `scaleUnique` in the Lean file.

For each segment with even one routed pair, use one such route
to mark these slots. At one scale the segments have disjoint edges.
Between scales the distance ranges are disjoint, since the scales
grow by eight. No slot is marked twice. Thus all active segments
together have sum of lengths at most 4Nk. Each contributes at most
its length in matched pairs. Consequently

    number of routable pairs ≤ 4Nk.

Routing even half needs k ≥ h/8 = Ω(log n). Equivalently no
completion to true inequalities at smaller width captures half the
matching on this layout. The matching can be realised by two greedy
orders on a direct sum of rank-one pairs, taking the second order
to reverse the first. A different layout putting each pair together
works immediately. This lower bound concerns the geometry of one
test, not the number of comparisons needed to optimise a matroid.

## What if the order is adversarial?

There is an exact simplification for **one fixed tree and one fixed
basis G**. Request every exchange at G. Over all orders making G
optimal, the following three worst values coincide.

1. The independent cut bound b.
2. The minimum monotone price capacity k.
3. The maximum directional triangular length of the fundamental
   graph itself, without completing it.

Pointwise b ≤ k ≤ the third value. For the reverse inequality take
a longest triangle across a cut. Put all other winners first, then
x₁,y₁,x₂,y₂,… in the triangle's order, then all other losers. No
later xⱼ can exchange with an earlier yᵢ. Thus every exchange goes
forward, which makes G optimal. The diagonal intervals are disjoint
single gaps on the same cut. The argument works for any fixed
bipartite graph directed from the first part to the second.

Maximising also over G gives exactly the [ordered paired
width](../structure/DELAY_PACKS.md#what-a-cut-measures) of the layout. Thus for
one fixed tree the freedom to add true inequalities in hindsight
cannot improve the worst-case width. This does not interchange a
maximum over orders with choosing **which** exchanges each of many
trees will serve. It also need not apply after a preliminary
transcript, which can forbid the constructed order.

## Consequence for prediction

In [shared representatives](SHARED_REPS.md) one may supply weighted
trees of total weighted size Kn. For the analysis, assign k hidden
slots per direction per tree after seeing the order. If every true
fundamental exchange is routable on trees of weight at least one,
the comparison bound is O(n log₂(2+kK)) in expectation for prediction
at fixed accuracy. Extra edges used to complete the requests need
not be exchanges. For exact optimisation the property on all orders
passes to minors. Lift an order by placing contractions first and
deletions last, restrict completed graphs to the surviving labels
and use the induced tree cuts. Lifted exchanges persist because the
contracted winners span the contractions and later winners are
independent over the minor ground together with the contractions.
Reverse and complement on duals as usual.

With only the independent cut condition b this argument pays
O(n log₂(2+bK log₂ n)) by the separator construction. The example
explains why the logarithm inside that bound cannot be removed by
a blanket conversion of a given path family. It leaves room for
other choices of layouts or disagreement matchings. In particular
the [ideal-extension test](../ideals/IDEAL_PAIRS.md) counts intervals over
all compatible orders on a larger graph. The separation here fixes
one order and one set of requests.
