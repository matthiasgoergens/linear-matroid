# Find the changes without finding either basis

[Covering signed changes](CHANGE_COVER.md) reduces two greedy runs to comparisons within a cover of size m and at most 2m final comparisons to outside labels.

[Choosing scans in advance](SCAN_ADVICE.md) can cost Ω(n log n) in the component bound. On binary translation switches the information threshold for linear charge is sharp.

A public split replaces a matroid M by a direct sum N of child
matroids, with retired losers represented by loops. Both greedy
runs see **the same unknown order**. Can we recover just the
correction from children to parent, before we solve any child?

Yes, in linear comparisons when each connected component of the
graph below admits boundedly many simultaneous changes of the
correction. Both underlying greedy problems can have arbitrarily
many simultaneous swaps in one component. This extends the
[median scan for one basis](../boundaries/SWAP_PIVOTS.md#an-exact-comparison-bound-without-repair)
by testing cancellation **at the same prefix**, before taking
components or counting swaps.

## The comparison bound

Fix a strict comparison transcript P, closed transitively. Minimise,
breaking ties by ID. Give M and N on the same m labels, of possibly
different ranks. All unweighted computation is free. Write

    h(I) = r_M(I) − r_N(I),
    d(x,I) = h(I+x) − h(I).

For the actual set I of predecessors of x, this is its signed change
in membership, with +1 for a parent-only winner. Find the entire
vector d. Neither basis is supplied.

Join x and y if at some ideal I of P with both labels available,

    h(I+x) + h(I+y) ≠ h(I) + h(I+x+y).

Equivalently, exactly one matroid makes them parallel nonloops
after contracting I. Taking the symmetric difference of the two
ordinary [swap graphs](../exchanges/SWAP_COMPONENTS.md) would be
incorrect. An edge can occur in both graphs with different witnesses.
For example on four labels, uniform ranks one and two both give
cliques at empty P, but swapping the first two changes the difference.

For each nonsingleton component C, restrict P to C. In any one
extension of this restriction, mark disjoint adjacent pairs that
can legally be swapped and individually change the projected
correction vector. Let a(C) be the maximum count. Let b(C) be the
maximum number of nonzero corrections in C in any one full extension.
These are finite unweighted searches. The maxima need not coexist
across components.

**Theorem.** Deterministic exact recovery costs

    O( Σ_C |C| log₂(1 + a(C)) ),       a(C) ≤ b(C).

Singletons cost zero. One can also use the bound without decomposing,
with the whole ground set as one part. Thus a split missing at most
e winners on every extension, with equal ranks, costs at most
O(m log₂(1+2e)) for e positive, and zero for e zero. The component
bound can be substantially smaller.

## Proof and algorithm

Swapping adjacent incomparable labels affects only those two
increments. The change at one is the negative of the change at
the other. Thus the graph is exactly the set of sensitive adjacent
pairs, including all possible prefixes.

The answer in C depends only on the order within C. Fix that order
and add it to P. Any two extensions are connected by legal adjacent
swaps (bubble the desired first label forward and repeat). No such
swap can change the answer in C. Every extension of P restricted to C
can be imposed this way, since any cycle would shortcut through the
outside to contradict the chosen order on C.

We also need **locality in the projected order**. For x in C and
predecessors D inside C, use the downward closure in P of D together
with all strict predecessors of x. This is a feasible prefix just
before x. From that prefix to any full predecessor set realising D
we can add the extra outside labels in topological order, keeping
x available throughout. No such addition changes d(x,·) by the
edge test. This gives a public table indexed only by D and x.
In particular disjoint projected swaps cannot interfere. For each
sensitive pair orient it so that at least one of its two corrections
is nonzero. Both orientations cannot give zero vectors. All choices
work together, and this projected order extends to a full one.
This proves a(C) ≤ b(C).

In each C start with the full range. The set before the range is
known, though its internal order may be unknown. Enumerate all
legal internal orders. If their local vectors agree, output the
common answer and stop. Otherwise partition into cheaper and dearer
halves by deterministic linear selection and recurse. Use the original
P for this calculation, retaining just the cuts needed to specify
the ranges. Each range is contiguous in the actual projected order.
Any allowed internal order can replace its contents independently
of the other ranges. Consequently every active range admits a
sensitive adjacent swap by the same bubble argument, and all active
ranges at a depth witness disjoint pairs in **one** projected order.

For the cost, pad the size to a power of two w less than twice |C|.
The capacity halves at each split. A node with packing maximum s
has children with maxima summing to at most s, by concatenation.
In units of linear selection cost the subtree costs at most 2ws
by induction, since an active node has s ≥ 1. Charging the first
t levels by volume and then applying this bound costs at most

    wt + 2(w/2^t)s.

Take t = ceil(log₂(1+s)). This proves the theorem.

## What cancels

Take a path of q diamonds, each made of two internally disjoint
two-edge paths between successive junctions. Add a closing edge z
between the end junctions, q ≥ 2. Let M be the cycle matroid of
this simple graph. Let N delete z and restore it as a loop. This
is a face of equal rank. With no comparisons, the ordinary swap
graph of M is complete, since any two edges lie on a common cycle.
In both runs put z last and scan the diamonds successively. Swapping
the final two edges of each diamond switches its winner, giving
q simultaneous pairs in each run. All q changes cancel.

On **every** order deleting z loses at most z and promotes at most
one other edge. Hence the difference scan has at most two simultaneous
pairs even without decomposing. More generally deleting a single
label works in every matroid. Every other greedy winner survives
deletion by diminishing returns, and rank cannot increase. This
example separates the parameters, not the optimal complexities.

## Recovering a whole history

In a public traversal compute these corrections as each split is
chosen. A decoder knowing the root mask can now propagate every
true mask downwards with no date bits. Conversely if the traversal
and the leaf answers are available, sum the corrections upwards
to get the exact root answer **without any mask advice**. This
works even for adaptive splits based on public comparisons. It
does not give the public algorithm access to the hidden root mask
while choosing splits.

For [promotion dates](PROMOTION_DATES.md), first verify at each
node that its trigger is dearer than every ordinary label of the
node, using a maximum and one comparison. Apply this test also to
descendant triggers if needed by comparing the cheapest trigger
with the dearest ordinary label in one scan. On the promised orders
all these tests succeed (the single collective test suffices).
The ordinary labels span and all triggers therefore lose in both
runs. Ignoring them leaves independent bottom groups. In each group
the transition deletes just one cheap vector, restored as a loop.
Thus the scan costs O(m) at a node of size m with no advice about
the winners. This pays O(nH) comparisons over that traversal for
H = 1 + log* n. The date lower bound there charges comparisons too,
so there is no contradiction.

For [future trees](FUTURE_TREES.md) use the public reference and
cover, including trigger charges. The bound of e missed winners is
uniform over all extensions, so the theorem applies directly.
A sufficient condition to eliminate the mask messages in O(nH)
comparisons is

    Σ over visits v and components C at v of |C| log₂(1+a(C)) = O(nH).

It suffices to achieve this after further comparisons of the same
total cost. The existing aggregate bound on Σ e does **not** imply
this estimate by the displayed whole-node bound. Even a single
large component could have many simultaneous pairs. Also, removing
the mask messages leaves the separate cost of naming hidden splits.

A sufficient condition for the original **linear** problem is to
construct a public traversal in O(n) comparisons with linear total
scan bound and linear total cost at the leaves. This is a sufficient
test for this approach only. We have no general construction.

## Checks

[Lean](../../LinearMatroid/ChangeScan.lean) checks invariance along
paths of irrelevant predecessors, the signed square identity,
simultaneous orientation of a packing and both selection cost
bounds for a padded scan tree. The order-extension arguments,
construction of the tree and applications are written proofs.
[Small binary tests](../../scripts/check_change_scan.py) enumerate
compatible orders, project the answer separately to each component
and check the recursive scan. They use sorting to simulate cuts
and count range volume, not the comparisons of a selection routine.
