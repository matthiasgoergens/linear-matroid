# Four arc-disjoint covers by increasing paths

[Five arc-disjoint covers](FIVE_PATHS.md) follow by deleting vertices to leave treewidth three.

On two complementary bases draw all improving fundamental exchanges,
from each cheaper outsider to every dearer row it can replace, in both
references. Let p₄ be the fewest paths in four path covers with no arc
used twice. Each cover partitions all labels, counting isolated vertices.

**Theorem.** For every fixed ε > 0, expected O_ε(n) weight comparisons
on every strict order suffice to specify an auxiliary problem of rank
w on u labels, all of whose optimum members win globally, with

    E[2w − u] ≥ p₄/8 − εn.

The stronger bound is p/(2·29) − εn for 29 covers with each arc used
at most seven times. This improves the previous [eleven covers with
reuse three](GEOMETRIC_PATHS.md). There is also a way to keep a
discount at every finite degree while obtaining four disjoint covers.

Neither the paths nor the full exchange graph have to be learned.
The new ingredient is a graph lemma about which side to simplify
**after** choosing a cut. It is specific to fundamental exchanges,
where we have the option to transpose. The [three-cover theorem](TRIPLE_PATHS.md)
still has the advantage of allowing general predecessor explanations.

## The graph lemma

From any finite simple bipartite graph with m edges, remove at most
**7m/29 vertices** so that one shore has maximum degree two. Vertices
can be removed from either shore. The final shore is chosen by the
algorithm. In a star we could simply name the leaves as that shore.

Ignore isolates and take the larger shore X as the target, with Y
opposite. Pay with the potential

    Φ = |Y| + Σ_{x∈X} v(deg x),       v(d) = (d−1) [d ≥ 3].

Initially Φ ≤ |Y| + m − |X| ≤ m. Hold X fixed for now.
Deleting a vertex y in Y reduces Φ by one plus its fee. Each
degree-three neighbour contributes two to the fee, each neighbour
of degree at least four contributes one. These are current degrees.

While a fee is at least four, delete that vertex. Each deletion
releases at least five units. Recheck degrees since fees can increase
as well as decrease. At termination delete every remaining target
of degree at least three. To see that this last step is affordable,
let each such target draw from each neighbour in Y

* 5/7 of a unit at degree three,
* 2/7 of a unit at degree four or higher.

A fee of at most three permits at most one degree-three neighbour,
and then at most one other paying incidence. Without a degree-three
neighbour there are at most three paying incidences. Thus each y
supplies at most its unit. A degree-three target collects 2 + 15/7
including its own potential. A degree-four target collects 3 + 8/7,
and higher degrees collect more. Every deletion is therefore funded
at 29/7 units or better. No independence assumptions enter the lemma.

## Converting deletions into a profit

Minimise with reference basis B, and let 1/2 ≤ ρ < 1 be rational.
For S ⊆ B let dₓ count the improving neighbours in S of each outsider x.
Define

    g(d) = min(1, 7d/29),
    h(B) = max_S [(1−ρ)|S| − ρ Σₓ g(dₓ)].

We can obtain E[w − ρu] ≥ h(B) − εn. First choose S to additive
expected tolerance εn by the [capped-cost comparison lemma](TRIPLE_PATHS.md#capped-costs-on-a-hidden-graph),
with arc prices 7/29. The proposals are public fundamental exchanges.
Use five successive batches of [set maxima](../../THEORY.md#verification-and-sampling)
on their endpoints in S to identify all outsiders with dₓ ≥ 5 and
all improving neighbours of the others. Compare each maximum with
its outsider and remove it before asking again. This also certifies
the remaining inactive endpoints cheaper where needed.

Temporarily omit every outsider of degree at least five. Apply the
graph lemma to the learned low-degree graph. Let A be the rows it
removes, and D all omitted outsiders, including those omitted initially.
Then

    |A| + |D| ≤ Σₓ g(dₓ).

Contract (B − S) ∪ A and delete D. The remaining rows form a basis,
and exchanges are exactly the induced graph since replacing one such
row amounts to the same original basis test. If the outsider shore
has maximum degree two, solve by [two predecessor forests](../graphic/PREDECESSOR_FOREST.md).
Each outsider is spanned by the inactive cheaper rows in its fundamental
circuit and at most two more rows. If the row shore has maximum degree
two, use the reversed dual and complement the answer. The exchange
graph transposes and the improving inequalities reverse with the order.
This explains why the graph lemma may choose either shore.

Restore D. Every loser in the small problem is still a loser after
restoration, by diminishing returns. Thus the computed basis together
with D contains every optimum member of the contraction. Restrict to
this list. Its optimum is unchanged and every member lifts to the
original problem since removing forced predecessors preserves a greedy
rank increase. Therefore

    w = |S| − |A|,       u = w + |D|,
    w − ρu = (1−ρ)|S| − (1−ρ)|A| − ρ|D|
           ≥ (1−ρ)|S| − ρ Σₓ g(dₓ).

This last inequality uses ρ ≥ 1/2. The temporary deletion of outsiders
and the contraction of rows play different roles in the final list.

## From the cut to paths

For k covers and arc capacity c, the [flow calculation](TRIPLE_PATHS.md#from-cuts-to-paths)
with c copies of each arc gives the minimum total path count

    p(k,c) = max_U [k|U| − Σₓ min(k,c dₓ(U))],

where dₓ(U) counts outgoing arcs to U. Parallel copies in a matching
cannot be used together. For complementary bases the cut separates
into two independent head sets, so at ρ = 1/2

    p(29,7) = 58 [h(B) + h(Bᶜ)].

Choose a reference fairly, and use tolerance ε/2 in its density
bound. This proves the stated factor. Replacing g by the larger
min(1,d/4) gives four disjoint covers by the same proof.

In fact mix the present **cost bound** with the geometric one in
proportions 4/5 and 1/5. Their weighted mean is bounded above by

    f(d) = min(d/4, 1 − (25/147)(3/5)^d),

since (4/5)(7/29) + (1/5)(40/147) < 1/4. Optimise this increasing
concave charge by the [finite bucket sketch](GEOMETRIC_PATHS.md#choosing-s-before-we-know-the-degrees).
On the chosen cut use the two fixed-cut procedures with those
probabilities, taking the geometric cutoff large enough for the
remaining tolerance. This gives the four-cover bound while still
giving a saving on columns with more than four hits. The sharper
7/29 slope and this tail estimate are separate options.

## Implication for arbitrary matroids

On a uniformly dense matroid take any public distribution on bases
with uniform inclusion probability ρ = rank/n. Use the union of
the fundamental improving arcs over these references. For any head
set U use S = U ∩ B. A label is an outsider with probability 1−ρ
and its degree into S is bounded by its union degree into U. Thus

    E_B h(B) ≥ ρ(1−ρ) p(29,7)/29.

It follows from [critical density](../prediction/CRITICAL_DENSITY.md)
that if the general linear conjecture fails, on its critical sequence
even 29 covers with reuse seven must have o(n) paths in expectation.
The distribution can be chosen after cheap comparisons provided its
conditional row probabilities are still uniform. One sampled basis
suffices for the comparison algorithm. The statement also holds
for four arc-disjoint covers. A strategy forcing a linear expected
path count throughout the critical density range would settle the
conjecture. This remains open.

## A separation and checks

Take [I | T] over the binary field with T = I + L + L² + L³ + L⁴
for a lower shift L, rank r ≥ 7. Interleave row i just before column
i in increasing index order. At I each column improves the next
four rows when present. At T, since T⁻¹ = (I+L)(I+L⁵+L¹⁰+…),
each row improves columns at offsets 0,1,5,6 when present.
Pair these four offsets respectively with 1,2,3,4 in the first
direction. Each pair of offsets gives a path cover, with 22 paths
in total. Eleven covers with reuse three therefore need at most
66 paths. But each row head has at most four incoming arcs, so in
29 covers with reuse seven it must start at least one path. Thus
p(29,7) ≥ r. This distinguishes the capacity tests on these references.
The earlier geometric discount already detects bounded degree here.

[Lean](../../LinearMatroid/FourPaths.lean) proves the graph lemma,
including the recursive deletions and the terminal count, for both
choices of shore. The matroid reduction, comparison cost and flow
applications are written proofs. The [checker](../../scripts/check_four_paths.py)
tests all 65,536 labelled 4-by-4 graphs and runs the two-forest finish
on 3,000 binary and 3,000 Vámos projections, checking against greedy.
