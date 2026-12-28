# Tight cuts from a spanning forest built before we know the basis

[Projected arrivals](PROJECTED_ARRIVAL.md) decide individual labels
using the smaller component across several references and both
orientations, with a comparison bound that adapts to earlier decisions.

Pick **any** reference basis B of a matroid M. Give every label x
a public integer mark c(x). We minimise in a hidden strict order,
breaking ties by label. Only weight comparisons are charged.

Here is a rule that gives many [safe scores](../ideals/PARALLEL_SCORES.md)
at once. It needs no optimum or sorted list. Write n for the number
of labels and nⱼ for the number receiving output score j.

**Theorem.** The algorithm below computes scores in expected

    O(n + Σⱼ nⱼ log₂(n/nⱼ))

comparisons on every input, omitting empty classes. It builds a
single forest in expected O(n) comparisons, reusable with other
marks. A proposed score vector can be checked in expected O(n)
comparisons even for unboundedly many different marks. For binary
marks computing the scores already costs expected O(n).

In decreasing score order, solve each class after contracting all
earlier classes and deleting later ones. These ordinary minor
problems are independent and their answers together are exactly
the true minimum basis G. The comparison bound above is for finding
the split. The cost of the class solves is additional.

## A path with two cutoffs

Use the fundamental graph of B. Its rows are B, its columns the
outside labels, with an edge i,z when B−i+z is a basis. Let w be
the true weight order. For **every** exchange b → x at G there is
a path joining b to x in the graph induced by

    rows i with w(i) ≥ w(b),     columns z with w(z) ≤ w(x).

The endpoints can occur on either shore. No weight bound in the
opposite direction is required.

[Keeping both cutoffs](WINDOW_GRAPH.md) simultaneously has a sharp
worst-case cost of ½ n log₂ n edges up to lower-order terms, even
for binary matroids. The algorithm here uses one cutoff at a time.

Here is the proof. Use the [intermediate witness](../ideals/PARALLEL_SCORES.md#the-test)
S between the prefixes of b and x, so b and x are parallel nonloops
after contracting S. Contract just B ∩ S first, and keep all remaining
rows and only the columns in S+b+x. The fundamental graph of this
minor is induced on those labels, by lifting exchanges. Its components
are direct summands. Contracting the rest of S cannot link different
summands, so b and x were already connected. This graph lies inside
the stated window.

In particular any reordering that inverts only pairs disconnected
in their respective windows preserves G. The criterion needs no
knowledge of which pairs are exchanges. One can even use different
reference bases to justify different inversions.

## Turn the row cutoff into scores

For each column z create a permanent hub h_z. Keep a separate vertex
for each label. A row i activates its star to the hubs of all its
neighbours at time w(i). A column z activates the single edge from
z to h_z at time w(z). Sweep from **dearest to cheapest**, inserting
all edges of a star simultaneously. At x's arrival give x the
maximum mark of a label in its component, including itself. Hubs
carry a sentinel smaller than every mark. An isolated label keeps
its own mark.

If b → x at G, the path theorem puts b and x together by b's
arrival. All necessary rows are active, and if either endpoint is
a column its own edge is active too. The hubs can already be used
before their labels arrive. Thus the score of b is at least that
of x. Stable sorting by decreasing score preserves every exchange
direction at G and proves the theorem's exact splitting rule.
The reversed dual gives a second rule. Combine any such scores
lexicographically, reversing a dual score back to the original
orientation.

**How conservative is this?** For every x the score dominates
the largest mark in x's component after contracting its strict
predecessors. Indeed contract just the predecessor rows. The hubs
and active rows give exactly that fundamental graph with the
column vertices renamed as hubs, apart from the isolated contracted
rows. Contracting predecessor columns can only split components.
All remaining column labels are present at their hubs.

When B = G we get equality. Every earlier column is spanned by
earlier rows, hence already isolated in the hub graph. Thus for
static proposals this computes the [least safe enlargement](../ideals/PARALLEL_SCORES.md#the-least-safe-enlargement-takes-one-step)
when given G. With an arbitrary reference the enlargement may
be strict. For example take the rank-one uniform matroid on a,b,c,
in that order, with B = {c} and only c marked. At b the true
contraction has only loops, yet b can still reach c via its hub.

## What knowing G buys

Even just the **least binary** enlargement for a single marked
label is equivalent to arbitrary matroid optimisation up to expected
linear extra comparisons. One direction is the algorithm above
after solving for G. For the other, freely extend M by a single
marked label t placed last. Its rank on X+t is

    min(r_M(E), r_M(X)+1).

Given any prefix S of old labels, in the contraction t is still
free at the remaining rank. Every nonloop b in this contraction
shares a circuit with t. Extend b to a basis and adjoin t. Every
loop is isolated. Hence the least score of b at arrival is one
exactly when b wins in M. This handles rank zero as well.

The equivalence explains why merely computing a safe enlargement
can be easier than making it the smallest one. The free extension
can make the reference graph return a single large class.

## Evaluate the scores without sweeping in sorted order

First compute a maximum spanning forest using the [repeated-key
forest algorithm](../graphic/LABEL_FILTER.md). It costs expected O(n)
comparisons even for quadratically many edges. Kruskal preserves
connectivity at every threshold, including after a whole block of
equal keys. Discard all other edges. Every nonisolated label
retains at least one edge. Its surviving star edges all have the
same answer, namely the maximum mark reachable at their common
insertion. We next give an algorithm on the forest.

**One threshold.** To test whether scores reach k, light the
vertices with mark at least k. At every vertex compute the best
bottleneck to any light, the maximum over paths of their minimum
edge weight. Give a light infinity, and use minus infinity if no
path exists. A bottom-up pass on each rooted tree propagates the
best descendant value capped at the intervening edge. A top-down
pass does the same from parent to child. Retracing an edge cannot
improve a path. This costs linear comparisons. An edge of weight
t is high exactly when either endpoint's value is at least t.

**Split.** Delete high edges to recurse on low ones. Contract all
low edges to recurse on high ones, assigning each merged vertex
the maximum of its marks. Both operations preserve the answers.

* At threshold t, a component without a light contains no active
  high edge, since a high edge already had a path to a light when
  it arrived. Deleting high edges preserves the component.
* An inactive low edge cannot touch a component already containing
  a light. At its later arrival it would reach that light and be
  high. Thus making every low edge active early does not enlarge
  any lit component, even by a path of several edges. This is
  precisely contraction.

These facts include ties. They hold for arbitrary graphs and even
hyperedges. The forest is used for cost.

**Three-way recursion.** Pick a uniform remaining label, find its
score j by comparing the forest edges with its weight and exploring
its component. Classify at j and j+1. Return all equal scores now,
delete scores at least j for the lower child and contract scores
at most j for the upper child. Each label's star goes intact to
one child or finishes.

At a node with m remaining labels we need only O(m) edges.
Contractions of other stars merge hubs but never merge a surviving
label with another vertex. Retain just the maximum-mark leaf hub
per star, dropping the other leaf hubs. They are irrelevant before
that star arrives and dominated thereafter. There are at most m
nonleaf hubs by the forest edge count. Discard isolated hubs.
Thus the two passes and pivot cost O(m).

For a label in a class of size f, a class of size g strictly to
its left becomes an ancestor pivot with probability g divided by
the total multiplicity in the closed interval of the two classes.
Indeed it must be the first pivot there, equivalently the earliest
in a uniform random permutation of labels. Summing outwards gives
at most ln(n/f) by g/(a+g) ≤ ln((a+g)/a). The right side costs
the same. Adding the final visit and summing over labels gives
the stated bound. The [uniform example](../ideals/PARALLEL_SCORES.md#the-least-safe-enlargement-takes-one-step)
forces Ω(n log n) for unrestricted marks even given G.

## Linear verification of proposed scores

In the forest give each edge its star's proposed score. Check isolated
labels directly. Visit distinct proposals k **in increasing public
score order**. Maintain the components of all edges proposed below k,
with their maximum vertex mark and minimum edge weight (infinity for
an isolated vertex). In the batch of k edges, contract these components.

1. Require every incident contracted vertex to have mark at most k.
2. Require each incident k edge to have weight **strictly less** than
   the stored minimum at both endpoints.
3. In the batch forest alone run the one-threshold test at k, using
   the stored marks. Require every edge to pass.

Merge the batch into the stored components. Each edge is scanned
a constant number of times. Only incident vertices are needed for a
batch, so the total is linear.

For necessity, an edge of score k cannot touch an equal-weight or
lighter edge of lower score, since at that edge's insertion it
would transmit k. In fact **every** lower edge in the incident
contracted component must be heavier. Take the first exception on
a path from the k edge. By its insertion the intervening edges are
present. This proves test 2 and therefore test 1. No active higher
edge can occur in the k edge's component on arrival. So a path to
a mark k survives the batch contraction, proving test 3.

For sufficiency, at a k edge's arrival inspect paths of active edges
starting there. None can reach a higher proposal. At the first such
edge, the preceding path belongs to its lower component, and test 2
would make that edge strictly lighter than the starting edge.
Test 1 therefore bounds all reachable marks by k, by following the
path through k edges and lower components. Test 3 supplies a path
to k since every lower component used along that path is already
active by test 2. This proves equality. Allowing equality in test 2
would be unsound for simultaneous arrivals.

## Scope

[Lean](../../LinearMatroid/ExchangeWindow.lean) proves the two-sided path
property in cut form and the reordering theorem from rank axioms,
using [the generalised support lemma](../../LinearMatroid/DotCells.lean).
[ArrivalScores.lean](../../LinearMatroid/ArrivalScores.lean) proves both
component identities behind recursion. The complexity, free extension
and verifier arguments are written proofs. [Finite tests](../../scripts/check_arrival_scores.py)
check all 4,032 four-label matroid, reference basis and order triples,
and compare the pivot recursion and verifier with direct sweeps on
1,500 random forests with ties.

The missing step for a general linear algorithm is to obtain useful
classes without paying for a large score alphabet or repeatedly
processing the same labels. Nothing here bounds the complexity of
the largest residual class.
