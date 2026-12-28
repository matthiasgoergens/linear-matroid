# How many increasing paths do improving exchanges need?

[Four arc-disjoint covers](FOUR_PATHS.md) follow from a bipartite deletion bound for fundamental exchanges.

Here is a way of looking for useful comparisons without predicting
the optimum. Take two complementary bases. Draw an arrow x → b
if x is cheaper than b and can replace b in the basis containing b.
Every path alternates sides and goes strictly uphill in price.
Allow **two arrows per source to be erased** after a cheap
preparation. Count isolated vertices as paths.

Suppose the fewest vertex-disjoint paths covering all n labels is p.
Using expected O_ε(n) further comparisons we can produce a rank-s
problem on u labels, all of whose winners are original winners, with

    E [2s − u] ≥ p/2 − εn.                                    (1)

In particular a linear path count gives a positive
[majority margin](../certificates/MAJORITY_CORE.md). Neither the paths
nor a matching have to be computed. The erasures must be specified
by the preparation. The graph itself can be hidden.

There is an arbitrary-rank version. On the [critical density
priors](../prediction/CRITICAL_DENSITY.md) that must exist if universal
linear comparisons fail, **every** cheap construction below admits
a cover by o(n) paths in expectation. Even the routing between
different reference bases can be prescribed. This is a necessary
condition. A two-base margin alone does not justify applying the
majority recursion on arbitrary unbalanced minors.

## A reference basis and two free endpoints

Minimise with strict keys. Fix a basis B, calling its members rows
and all other labels columns. The usual support T(x) of a column
is its fundamental circuit minus x. More generally the preparation
can supply any T(x) ⊆ B and any certified cheaper labels D(x) such
that x is spanned by D(x) ∪ T(x). Earlier columns are allowed.
Reserve up to two rows of T(x) per column. For example reserve the
two dearest using two [set maxima](../../THEORY.md#verification-and-sampling)
batches, removing the first maximum before the second. Each choice
can depend on earlier answers.

Keep an arc x → b precisely when b is an unreserved member of T(x)
dearer than x. Use N(S) for the columns sending at least one such
arc into S ⊆ B. For a fixed 0 < ρ < 1 define

    h(B) = max_S [(1−ρ)|S| − ρ|N(S)|].

The support and reservation choices are implicit. For every fixed
order, in expected O_ε(n) comparisons after preparation, produce
a restriction of a contraction with rank s and size u such that

    E [s − ρu] ≥ h(B) − εn.                                  (2)

This holds with ρ = rank(M)/n, without a lower bound on either
shore size. For real ρ one can use a rational within ε/4 and halve
the internal tolerance, since both scores change by at most εn/4.

**Find the cut.** Use [submodular pivot descent](../batches/SUBMODULAR_PIVOT.md)
with the modular objective ρ|X| − (1−ρ)|S|. Every retained row
requires buying all its cheaper unreserved neighbours, so feasibility
means X ⊇ N(S). The empty initial vector and a sufficiently large
constant D give the additive εn guarantee. We can choose the empty
solution if the computed score is negative.

**Filter the unpaid labels.** Contract C = B − S. Rank is s = |S|.
Keep every bought column in X. Every other column x has an explanation
using D(x), the unreserved support rows in S, and at most two
reserved rows in S. Every listed unreserved row is cheaper by the
cut guarantee. We can use all those earlier labels as predecessors
without learning their internal order. Each row in S can use itself.

Run the [two predecessor forests](../graphic/PREDECESSOR_FOREST.md)
on rows S and unpaid columns only. Use the full contracted matroid
for span tests. In particular a bought column can still occur as a
predecessor. This last point matters. Deleting X from the matroid
before forming the explanations could invalidate them.

To recall the proof, minimise each support over its predecessors.
Discard empty supports and join the two endpoints, using a root
for a missing endpoint. Over any set containing the predecessors,
a spanned edge equates the ground status of its ends by exchange.
An end is grounded if spanned or the root. Two grounded ends
span the edge. Keep a minimum spanning forest. For each chord
its cheaper forest path equates its ends over the path labels and
all the relevant predecessors. If these span the chord discard it.
Otherwise one end suffices to span it with these predecessors, so
replace it by a root edge. In the second graph every cycle passes
through the root. Every rejection by its minimum spanning forest
is thus spanned by earlier labels in the full contraction. The
argument uses only local explanations for the edges actually drawn.

The second forest keeps at most s labels. Their union with X contains
every contracted winner and has size u ≤ s+|X|. Restrict to this
union. Its optimum is unchanged and lifts by diminishing returns.
Thus s−ρu ≥ (1−ρ)|S|−ρ|X|, proving (2). All the claimed winners
lift on the actual order even if the algorithm has no idea which
rows of B are true winners.

## From one cut to paths

Use a public distribution on reference bases with each label a row
with probability ρ = r/n. Such a distribution exists when
r(A) ≥ ρ|A| for every A. Indeed for any linear functional sorted
decreasingly, maximum greedy fills every prefix to rank and so
dominates the constant vector ρ by summation by parts. Separation
puts that vector in the convex hull of bases. Rational weights
suffice by the finite rational constraints.

After preparation fix supports and reservations for every reference
in the distribution. Take the union of the resulting uphill arcs.
Its minimum path count p satisfies the pointwise bound

    ρ(1−ρ) p ≤ E_B h(B).                                     (3)

Indeed for any head set A let L be all direct predecessors in the
union. At reference B use S = B ∩ A. Then N(S) ⊆ L − B.
Average the defining inequality for h(B) to get the right hand
side at least ρ(1−ρ)(|A|−|L|). Maximise over A.

For completeness, put tails and heads on opposite copies of the
labels. A matching joins singleton paths without cycles, since
all arcs go uphill. Conversely p paths supply n−p matching edges.
The maximum matching leaves exactly max_A (|A|−|L|) heads free.
Start at all unmatched heads, following nonmatching edges to tails
and matched edges back. Every reached tail is matched or there is
an augmenting path. All neighbours of reached heads are reached
and the matched reached heads correspond bijectively to the reached
tails. This attains the deficit, and every matching loses at least
the deficit on every set.

It suffices to draw **one** B and apply (2). For complementary
bases with equal probability, the two matching problems are
disjoint on the doubled ground set, so p is exactly twice the
sum of the two h values at ρ = 1/2. Choose the better of the two
computed margins to get (1), or just draw one fairly.

For ρ bounded away from zero and one, a linear expected path count
therefore contradicts the critical prior property that every cheaply
specified auxiliary matroid whose winners lift has expected positive
density excess o(n). Take each fixed ε first, then let ε decrease.
Consequently a construction forcing Ω(n) paths on every uniformly
dense instance throughout the possible critical densities would
give universal expected linear comparisons. The constants can depend
on a fixed limiting density. No such construction is known.

## Prescribe how the paths switch bases

Take a multiset of l bases in which each label is a row a times
and a column b = l−a times, a,b positive. Give each row occurrence
b tickets and each column occurrence a tickets. At every label
pair its ab incoming row tickets with its ab outgoing column tickets
by **any bijection**, even chosen with knowledge of all prices.
Each such pair is a vertex. Within one reference draw all ticket
arcs over each allowed uphill arc of that reference.

The minimum path count on these abn vertices, divided by ab, is
exactly

    Σ_B l h(B) / (ab) = E_B h(B) / [ρ(1−ρ)].                 (4)

In the doubled graph the references separate completely, regardless
of the bijections. In one reference the worst Hall deficit uses
all tickets of every touched row since the neighbourhood is unchanged.
It is max_S [b|S|−a|N(S)|] = l h(B). Every ticket path projects to
a strictly increasing sequence of distinct real labels. Thus hard
priors require long paths even under prescribed changes of reference.
For example if every such path had at most k labels, at least abn/k
paths would be necessary. More generally a set meeting each path
at most once has size at most the path count. The bijections can
therefore be optimised as a proof device without informing the solver.

## Limits and checks

The uniform matroid of half rank admits a misleading reference
pair. Alternate the two colours in price order. Even after *any*
two outgoing erasures per label the minimum path count is at most
six. In either direction, take the last row of a nonempty subset
of s rows. The first s−1 columns precede it, but erasures from
different columns could all target that row. Instead use the third
last selected row when s ≥ 3. At least s−3 columns precede all
three and each retains a neighbour. Thus each Hall deficit is at
most three. Selecting the cheapest half as one reference instead
gives a linear deficit immediately. The choice of bases matters.

[Lean](../../LinearMatroid/ImprovingPaths.lean) checks support reduction,
classification into forest edges, lifting given discard certificates,
the density and incidence arithmetic, and the predecessor count
on a path. The matching construction, probabilistic argument and
comparison algorithm are written proofs. The [binary check](../../scripts/check_improving_paths.py)
uses all 168 invertible rank-three binary matrices against all 720
orders, plus one seeded order for each of the 20,160 invertible
rank-four matrices. For zero, one and two dearest reservations it
checks the path count via matching and the binary one-forest filter
on a maximising cut in each orientation. All 423,360 path counts
and 846,720 projections passed.

[Three covers](TRIPLE_PATHS.md) gives partial credit for the
first two hits without having to name the rows in advance.
