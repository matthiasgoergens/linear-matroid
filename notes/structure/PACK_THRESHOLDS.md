# Charge only improving exchanges

A cheap approximate scan produces a basis F. Verify F once. Even if
verification fails, the *order* of the failures restricts how many
decisions we can lose. This gives a bound sensitive to the unknown
input order. It does not require the algorithm to guess the optimum.

## The parameter

Break ties by identity and minimise. Fix a subcubic leaf layout.
For a basis F write x → y if x is inside, y outside and F−x+y is a basis.
Across a cut, take a list of distinct sources on one side and distinct
targets on the other, with

* xᵢ → yᵢ but no xⱼ → yᵢ for j > i,
* w(yᵢ) < w(xᵢ) and w(x₁) < ⋯ < w(xₜ).

Let k be the largest length over bases, edges and cut directions,
including the same tests in the dual with reversed prices. Dropping
the second bullet recovers the [paired width](DELAY_PACKS.md).
For minors, keep the layout with empty positions. Lift a minor basis by
adjoining a fixed basis of the contracted set. Single exchanges between
surviving labels are preserved in both directions by the contraction
rank formula. Apply this also to the dual. Thus k never increases.

**Theorem.** On any supplied layout, exact optimisation takes expected
O(n log₂(k+2)) comparisons on each fixed input, without knowing k.
The expectation is over the algorithm's coins. Structural work is free.
There is no claim of finding the best price-dependent layout for free.

## What failed verification buys

For any F, find the true maximum neighbour h(y) of every nonloop
outsider y by one [batched set maxima call](../../THEORY.md#verification-and-sampling)
in expected O(n) comparisons. The neighbours together with y are its
fundamental circuit. Delete the most expensive element of each such
circuit and all loops. Every deletion is safe simultaneously, since
each deleted label is spanned by cheaper labels in the original scan.
In particular if b outsiders are cheaper than h(y), and these bad
outsiders use d distinct maxima, we delete exactly

    corank − b + d

distinct labels. Even a single maximum can block many outsiders.
The challenge is to control b.

## Why the bad outsiders are few

Use the [forward pack pass](DELAY_PACKS.md#the-algorithm-for-any-nested-partitions)
to produce F. Each stage sorts packs by maximum inside each block,
concatenates adjacent pairs, and preserves internal order. Blocks
coarsen. At the end sort packs globally and scan in concatenated order.

For a bad y put x = h(y). Greedy saw x before y, so y's final pack
maximum is at least w(x). Charge y to the first stage at which

    oldKey(y) < w(x) ≤ newKey(y).

Then x was outside y's block. Otherwise y would precede x in that
block since oldKey(x) ≥ w(x), and all subsequent stages preserve
their relative order. Only the first half of a concatenation can
cross a threshold, costing at most 2^(j−1) targets at stage j.

In each block choose one charged y per charged output pack. In
pack order the associated w(x)'s strictly increase, since an earlier
output maximum is below every later input maximum. Thus no later
x can be adjacent to an earlier y, by maximality. All witnesses
are improving exchanges in a single basis.

For blocks obtained by cutting edges Dⱼ, group witnesses by the
first cut edge on the path from y to x, with direction. Each group
belongs to one block and satisfies both bullets. Consequently

    b ≤ Σⱼ 2^(j−1) · 2k |Dⱼ|.

Use the [same schedule](DELAY_PACKS.md#scheduling-bounded-widths)
on m live labels, dualising for corank at least m/2. For guess g,
cut at scales tⱼ = 32(g+1)8^j < m and include all coarser cuts,
giving |Dⱼ| ≤ 8m/(7tⱼ). The displayed bound is below m/4 when
g ≥ k. Sorting the packs costs O(m log₂(g+2)) comparisons.

Try guesses 1, 2, 4, 16, 256, … until at least m/4 deletions are
certified, restarting the guesses on the smaller minor. Each attempt
uses a fresh verification call. Success is observable and at worst
the schedule becomes a full sort. The sum of log₂(g+2) through the
first sufficient guess is O(log₂(k+2)). Summing over geometrically
shrinking minors proves the theorem.

## A separation on every layout

Say a is at least as strong as b if it can replace b in every basis
containing b and missing a. If the labels can be partitioned into d
lists in which earlier (cheaper) labels are at least as strong as
later ones, then k ≤ d on **every** layout. Indeed for i < j,
F−xᵢ+yᵢ contains xⱼ but replacing it by xᵢ would be illegal.
The dual reverses strength by complementation and we reverse prices.
The algorithm needs no lists.

Here is a family with d = 2 and ordinary paired width Ω(n) on
**every** layout. Use [3-monotone bipartite expanders](https://arxiv.org/abs/1501.05020)
on m ordered rows and m ordered columns, with expansion ε in (0,1].
Add the identity matching. Regard edges as occupied cells. Degree is
at most four and the cells are covered by four increasing matchings.
Make a transversal matroid with one slot per occupied cell and
five labels per row and per column. Row group i may use any cell
in rows 1 through i, and similarly for columns. Larger indices have
larger neighbourhoods, hence are stronger. Price each type in
decreasing index order with arbitrary interleaving between types.

Mark one label per group. Every subcubic layout has an edge with
at least 2m/3 marks on each side (take a centroid of the marks and
its heaviest branch). Choose the side with a ≤ m/2 row marks and
write b for its column marks. If |a−b| ≥ εm/10, that many identity
cells cross. Otherwise a > m/4 and at least (1+ε)a−b ≥ 0.15εm
cells cross by expansion. Select a linear number of crossing cells
from one increasing matching with the same cut direction.

Write these cells (iₜ,jₜ) in increasing order. Sweep rows and columns
in their respective orders, interleaving so each selected row iₜ
immediately precedes column jₜ. This is possible since both index
sequences increase. At each step match one label of this group to
each newly covered cell. Include the marked row label xₜ on its
selected cell and omit the marked column label yₜ. Five copies
suffice. The resulting F fills all slots. Each xₜ → yₜ is possible
by direct replacement. At the end of column jₜ the labels picked
so far exhaust the swept union and have no neighbours outside it.
The entire neighbourhood of yₜ also lies there, so removing any
later x cannot make room for yₜ. This is an ordinary triangular
list of linear length.

Thus optimising the layout alone cannot recover the improvement.
This separates parameters, not lower bounds for algorithms. With
the two sorted lists supplied, even merging them would be cheap.

## Scope of the checks

[Lean](../../LinearMatroid/PackThresholds.lean) proves the crossing from
a trace with local order preservation, uniqueness of the straddling
pack, the ordered triangle and rejection of the blocker given the
circuit span. The schedule, set maxima bound and example are paper
arguments. Run `python3 -B scripts/check_pack_thresholds.py` to audit the
forward algorithm on all Vámos orders and random binary layouts.
The audit uses direct maxima and known ranks as a test oracle.
