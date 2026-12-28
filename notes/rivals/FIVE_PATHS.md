# Five disjoint covers and a treewidth finish

For two complementary bases, draw both sets of fundamental improving
exchanges. Each arc goes from a cheaper outsider to a dearer row it
can replace at that reference. A path cover partitions all labels
into directed paths, including isolated vertices. Write p(k,c) for
the minimum total path count of k covers using each arc at most c
times across all covers.

**Theorem.** On every fixed strict order, for any fixed ε > 0 we
can specify an auxiliary matroid of rank w on u labels whose minimum
basis is contained in the original minimum basis, with

    E[2w − u] ≥ p(100,19)/200 − εn ≥ p(5,1)/10 − εn.

The cost is expected O_ε(n) comparisons with unweighted work free.
This improves the [four-cover test](FOUR_PATHS.md) for fundamental
exchanges. It does not require learning the paths. The new step
uses the [treewidth solver](../exchanges/EXCHANGE_BOUNDARY.md) on an
induced subgraph selected after the cut.

## One reference, any rank

Let B be a basis and 1/2 ≤ ρ < 1 rational. For S ⊆ B let dₓ(S)
count the rows in S that outsider x can replace and beat. Use

    g(d) = min(1,19d/100),
    h(B) = max_S [(1−ρ)|S| − ρ Σₓ g(dₓ(S))].

We obtain E[w − ρu] ≥ h(B) − εn. Choose S by the
[capped-cost algorithm](TRIPLE_PATHS.md#capped-costs-on-a-hidden-graph)
with public price 19/100 per proposed exchange. This costs expected
linear comparisons for fixed additive tolerance εn. Only now use
six batched set maxima on the supports in S, removing each maximum
before the next query and comparing it with its outsider. Temporarily
omit all outsiders with at least six hits. For every other outsider
we now know every improving edge into S.

In this learned graph of m edges [delete at most 19m/100 vertices](../exchanges/WIDTH_THREE.md)
to leave treewidth at most three. Let A be the removed rows and D
all omitted outsiders, counting also those with at least six hits.
Then |A| + |D| ≤ Σₓ g(dₓ(S)). Contract (B − S) ∪ A and delete D.
At the remaining basis S − A the improving graph is exactly the
induced graph. Each exchange lifts to the identical original basis
test. Use the treewidth solver to find the optimum J of this minor
in expected linear comparisons.

Restore D and restrict the contraction to J ∪ D. Rejections persist
under restoration by diminishing returns, so the restriction contains
all winners of the contraction. These winners lift globally. Thus

    w − ρu = (1−ρ)|S| − (1−ρ)|A| − ρ|D|
           ≥ (1−ρ)|S| − ρ Σₓ g(dₓ(S)).

The auxiliary problem may still be hard. Its improved density is
the point. If the constant five alone is desired, the published
m/5 deletion bound to treewidth two cited in the graph lemma already
suffices by the same reduction.

## The path consequence

For any head set U let dₓ(U) count outgoing arcs of x into U in the
whole graph. The [matching and cut identity](TRIPLE_PATHS.md#from-cuts-to-paths)
with c parallel copies of each arc gives

    p(k,c)/k = max_U [|U| − Σₓ min(1,c dₓ(U)/k)].

With complementary bases at ρ = 1/2, the two shores separate, so
p(100,19)/100 equals twice the sum of their h values. Draw a reference
fairly and use tolerance ε/2. The second inequality in the theorem
follows by 19/100 ≤ 1/5.

For the full critical-density argument, take a distribution of bases
having uniform row marginal ρ and use the union of their arcs. In
each reference test S = U ∩ B. The local degree of a column is at
most its union degree and it is a column with probability 1−ρ. Hence

    E_B h(B) ≥ ρ(1−ρ) p(100,19)/100.

Consequently on the [critical priors](../prediction/CRITICAL_DENSITY.md)
forced by failure of universal expected linear comparisons, even
100 covers with reuse 19 must have o(n) paths in expectation. This
holds for every cheaply chosen distribution with conditionally
uniform row marginals. A universal way of forcing a linear path
count remains open.

One can retain a discount for high degrees. On the same cut mix this
procedure with the [geometric one](GEOMETRIC_PATHS.md) in proportions
9/10 and 1/10. The average charge is bounded by

    min(d/5, 1 − (25/294)(3/5)^d)

since (9/10)(19/100) + (1/10)(40/147) < 1/5. Choose the cut for
this concave charge using the finite bucket sketch there, reserving
part of ε for truncation and part for the fixed-cut procedures.
This gives the five-cover guarantee and a saving at every finite
degree, with a weaker slope at small degrees than 19/100.

## A strict difference from the previous capacities

Over the binary field take [I | T] with T = I + L + ⋯ + L⁵ for a
lower shift L, rank r ≥ 14. Place row i immediately before column i
in increasing index order. From column i there are arcs to rows at
offsets 1 through 5 in range. Since T⁻¹ = (I+L)(I+L⁶+L¹²+…),
row i sends arcs to columns at offsets 0,1,6,7,12 among others.
Match the five offsets in each direction in the order listed.
Each pair of offsets forms a path cover since degrees are at most
one in each direction and prices increase. Altogether these covers
have 41 paths, so 29 covers with reuse seven need at most 7·41 paths.
But in 100 covers with reuse 19 each row must start at least five
paths, as it has at most five incoming arcs. Hence p(100,19) ≥ 5r.
This separates the capacity tests on these references. The geometric
test also detects bounded degree here.

The comparison and flow reductions above are written proofs.
The [graph lemma](../exchanges/WIDTH_THREE.md#checks) has separate
Lean accounting and finite graph checks.

[Support sweeps](../exchanges/SUPPORT_SWEEP.md) allow arbitrary certified predecessors in the treewidth and five-path arguments.
