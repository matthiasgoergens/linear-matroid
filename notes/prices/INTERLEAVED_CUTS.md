# Separating all disjoint brackets at once

[Closing at a deadline](EXPIRY.md) gives a deterministic linear-comparison
split into ordinary minors sharing a slot per block, with at most εn
prediction errors for fixed ε. It uses the hidden exchange graph.

The [radius construction](BRACKET_RADIUS.md) separates any family
of disjoint terminal bands. Can we choose one deletion set that
separates **every pair** of labels with disjoint original brackets?

There is a useful test on the transcript. There is also an obstruction
even for arbitrarily large fixed radii. In graph language the demand
edges join disjoint intervals. For context, [Chekuri and Madan](https://chekuri.cs.illinois.edu/papers/multicut-demand-graph.pdf)
study how the demand graph affects multicut approximation. Here we
delete vertices, including terminals, and ask what is guaranteed by
a lower bound on the distances of demand pairs.

## A common priority order

Let H have nonempty intervals I₀(v) ⊇ … ⊇ Iᵣ(v) of integer slots,
r ≥ 1. Across each edge every new interval lies in the other
endpoint's previous interval. The following uses only these facts.

Give all slots a single priority permutation. Write fᵢ(v) for the
first slot of Iᵢ(v) in that permutation. Let S count changes of f
over all vertices and steps. Delete the vertices that change in a
step with the fewest changes. This costs at most S/r vertices.

**Every remaining component shares an original slot.** If x,y
survive and are adjacent, fᵢ(x) was available to y at step i−1
and vice versa. As neither favourite changed, each is at least as
good as the other. They coincide. Equality propagates along paths.
For intervals, having a common slot is equivalent to having no
disjoint pair, by comparing the largest left and smallest right
endpoints.

One can minimise S by interval dynamic programming. Each step has
an outer and inner interval. In a range [a,b], keep all steps whose
outer interval lies in the range. Try each first slot j. Charge one
for each such outer interval containing j whose inner interval misses
j. Recurse independently strictly left and right, since an outer
interval avoiding j lies on one side. Empty ranges cost zero.
Store the minimising choices. No weight comparisons are needed.

For any positive mass μ on slots an upper bound on the minimum is

    S ≤ Σᵥ Σᵢ (1 − μ(Iᵢ(v))/μ(Iᵢ₋₁(v)))
      ≤ Σᵥ ln(μ(I₀(v))/μ(Iᵣ(v))).

Use one random priority order drawn by sampling without replacement
proportionally to mass. Conditional on the first draw in a set, its
identity is proportional to mass there, by summing over earlier
draws outside it. A change occurs precisely when the first draw in
the outer interval misses the inner one. Apply 1−x ≤ −ln x and
telescope. The first bound is often better. A vertex that loses
nearly its entire range in one step pays at most one for that step.

On the public graph of BRACKET_RADIUS this gives ordinary block
minors missing at most εn + S/r winners altogether, by adding these
deletions to its reference mask. Every nonsingleton block has a
common original slot. Block sizes can still be large.

## Why distance alone cannot suffice

**Theorem.** Fix any r ≥ 1, b ≥ 1 and 0 < δ < 1. There are finite
graphs satisfying the interval conditions above in which retaining
even δ of the vertices is impossible if each surviving component
must have its original intervals hit by at most b slots. The slots
can be different for each component. For b=1 this is the proposed
all-pairs separation. In particular the minimum switch count can
exceed (1−δ)rn.

Take m = 2r+2. Use all increasing m-tuples x of integers in [1,N].
Join x,y when they strictly interleave in either direction, for
example

    x₁ < y₁ < x₂ < y₂ < … < xₘ < yₘ.

Set Iᵢ(x) = [xᵢ₊₁, xₘ₋ᵢ]. Interleaving gives both inclusions at
every step. Even the final intervals overlap along an edge. We
first prove a weighted statement and then use twins for weights.

### No random solution can often keep every tuple

Choose k with b/k < δ/4 and a positive mesh η with (m−1)η < δ/4.
Consider **any** distribution over feasible retained sets. In each
outcome assign each retained tuple one of its component's b covering
slots within its original interval. Define the unnormalised CDF

    Fₓ(t) = Pr[x retained and assigned a slot ≤ t].

Colour each (m+1)-set by the vector obtained by removing each
element t in increasing order and recording floor(Fₓ(t)/η) for
the remaining tuple x. There are finitely many colours depending
only on m,η. By finite Ramsey choose N large enough that a set of
3km points is homogeneous. This N is uniform over all distributions.

Use those points in order in triples. For each coordinate in turn
use k triples, one per tuple in the same order. The middle points
define k pairwise interleaved tuples. Give each coordinate its own
private neighbourhood (left point, right point] of its triple.
All these neighbourhoods are disjoint.

For a selected tuple x the chance of retention with its assignment
outside its own neighbourhoods is at most (m−1)η. Indeed between
two successive coordinates, the right probe of one triple and the
left probe of the next occupy the same insertion index in x.
Homogeneity makes their CDF difference less than η. These m−1 gaps
cover all possible leakage since assignments lie in [x₁,xₘ].

All retained members of this clique are in one component, so at most
b can use their own disjoint neighbourhoods in any outcome. Therefore

    Σ over the k tuples Pr[retained] ≤ b + k(m−1)η < kδ/2.

Some tuple has retention probability below δ/2.

### From a bad tuple to one hard instance

In the finite zero-sum game, one player chooses a tuple and the
other a feasible retained set, paying its membership bit. Minimax
gives a probability distribution on tuples under which **every**
feasible set has mass at most δ/2. Round to rational masses with
total absolute error less than δ/2 and clear denominators. Replace
each tuple by that many identical copies, dropping zero counts,
and join all copies across each original edge. Join same-tuple
copies too.

Any feasible retained set projects to a feasible set of original
tuples, since their copies are joined and edges lift completely.
Its retained fraction is bounded by the rounded mass of that
projection, strictly less than δ. All interval inclusions survive.
The radius-r property and even the stronger sequence of nested
intervals thus allow this failure. The proof gives very large
instances and asserts no efficient way of finding their weights.

## Inside a binary matroid

There is a related obstruction for an **actual optimal exchange
graph**. Take the inflated example with M vertices, ordered by
coordinate r+1, breaking ties by ID. For each vertex i introduce
a row label with vector eᵢ and a column label with vector

    eᵢ + Σ_{j < i adjacent to i} eⱼ

over the binary field. Both sides are bases by triangularity.
Give both labels the original vertex's entire interval sequence.
Put their weights in slot xᵣ₊₁, ordered by vertex within each slot,
row before column. A sorted external chain supplies these slots.
The rows form the optimum. Indeed a column's exchangeable rows
are exactly its support and every one is cheaper. All those edges
satisfy the cross inclusions. A transcript consisting only of the
chain and tests locating each label inside its successive brackets
need not certify any of these edges. Along each edge the two final
intervals overlap, so either endpoint can come first in a completion
of those tests.

After d vertex deletions at least M−d private pairs remain intact.
Contract each intact pair as a graph edge, ignoring damaged pairs.
The graph on intact pairs contains the original induced edges.
If b slots covered the intervals in each surviving exchange
component, the intact vertices would give a feasible set upstairs.
Hence d > (1−δ)M, approaching half the matroid size. Deleting all
rows always suffices in a bipartite graph.

This is a limitation of deductions from the interval properties.
We have not forced this transcript on the specific forecasting
algorithm. Nor is this an optimisation lower bound. On the displayed
family, even allowing either order inside each private pair, greedy
chooses the cheaper member of each pair. Every prefix of complete
pairs spans the corresponding coordinate prefix, so M comparisons
suffice with this promise. Any use of the obstruction toward harder
instances must account for that easy alternative.

[Lean](../../LinearMatroid/InterleavedCuts.lean) checks cross inclusion,
the CDF gap count, private-site and clique counting for finite
rational laws, and the stability and averaging lemmas. The dynamic
program, Ramsey and minimax steps and binary construction are
written proofs.

Run `python3 -B scripts/check_interleaved_cuts.py` for 84 exhaustive checks
of the priority algorithm and sampled binary instances at radii
one through four. The latter check interleaving, twins and greedy
with both orders of each pair. They do not test the Ramsey sizes.
