# A discount at every finite exchange degree

[Four arc-disjoint covers](FOUR_PATHS.md) follow from a bipartite deletion bound for fundamental exchanges.

Take two complementary bases and draw improving exchanges uphill
in price. Use **eleven covers** by increasing paths, allowing each
arc at most **three times** in total. Write p for the minimum total
number of paths. Each cover partitions all labels into paths,
including singletons.

For every ε > 0 we can specify an auxiliary problem of rank w on
u labels, all of whose winners lift to original winners, with

    E[2w − u] ≥ p/22 − εn.                                    (1)

This costs expected O_ε(n) comparisons on each strict order.
There is a stronger test below with a discount even at degree 100.
Only fundamental exchanges are used here.

The idea is to switch direction **after** finding a promising
set of rows. In the primal a column with three hits can cost a
whole unit. In the dual even a column with many hits can contribute
towards the saving. We can use both bounds on the same cut.

## A strict separation

Over GF(2), take [I | T] of rank r ≥ 5 with T = I+L+L²+L³
for L the lower shift. Use the two displayed bases and the order
row₁, column₁, row₂, column₂, … . Column i can improve rows at
offsets 1,2,3. Since T⁻¹ = (I+L)(I+L⁴+L⁸+…), row i can improve
columns at offsets 0,1,4 among others. Ignore out-of-range indices.

Pair the three offsets on each side in the listed order. For each
pair use all arcs of those offsets. In- and out-degrees are at most
one and all arcs go uphill, so these are three arc-disjoint path
covers with 1+2+3+0+1+4 = 11 paths altogether. Yet each row has
at most three incoming arcs, hence must start a path at least twice
in eleven covers with reuse three. Thus p ≥ 2r. This separates the
unreserved [three-cover test](TRIPLE_PATHS.md) at the displayed
references. It gives no lower bound on other algorithms.

## Fix a reference basis

Write B for the rows and m for the number of outsiders, called
columns. Use a rational density 1/2 ≤ ρ < 1 and put α = 1−ρ.
At S ⊆ B let dₓ count rows of S that column x can replace and beat.
Define

    f(d) = min(40d/147, 1 − (125/147)(3/5)^d),
    h(B) = max_S [α|S| − ρ Σₓ f(dₓ)].

We obtain E[w − ρu] ≥ h(B) − εn. First suppose S is given.
Contract B − S. Choose columns X to keep temporarily and further
rows A ⊆ S to contract. In the restriction to (S − A) ∪ X,
the surviving rows are a basis. Their improving graph is exactly
the induced graph, by the definition of basis exchange.

Suppose we can solve this restriction cheaply. Restore the m−|X|
excluded columns. The restricted answer together with those columns
contains the restored answer, because restoring columns preserves
rejections. Restrict the contraction to that list. Its rank is
w = |S|−|A| and its winners lift by contraction. Thus

    w − ρu ≥ α|S| − ρ[m−|X| + (α/ρ)|A|].

## Why a single hit is free in both directions

Here is the precise dual shortcut. Work in any minimisation
instance with a reference basis R. Call some rows private if they
have at most one improving neighbour each. Suppose **every outsider
has at most two improving neighbours among the other rows**. Given
the improving graph, the optimum takes expected O(n) comparisons.

For every outsider y with a private neighbour choose the dearest
such row b(y). The private sets are disjoint, so these maxima cost
at most n comparisons. Each y wins. Indeed it is cheapest in the
fundamental cocircuit of b(y). Contract all these winners and omit
all the b(y) from the spanning row list, keeping them as labels.
The list length now equals the rank.

Every remaining outsider has an explanation by its old fundamental
circuit using cheaper rows and at most two nonprivate endpoints.
For b(y) use the same circuit as for y, now with y contracted.
Inactive rows were cheaper than y and hence cheaper than b(y).
Other private improving neighbours of y are cheaper than b(y) by
the maximum choice. Only the two nonprivate endpoints can remain.
The rows on the list explain themselves. These are precisely the
hypotheses of the [predecessor forests](../graphic/PREDECESSOR_FOREST.md),
which give the exact answer since the list length equals rank.
This reasoning does not assume that arbitrary simultaneous swaps
are legal.

## Two choices on one cut

Take a fixed K ≥ 3 with (3/5)^K ≤ ε/4. Use K+1 batched
[set maxima](../../THEORY.md#verification-and-sampling) on restricted
supports, removing the maximum each time. This identifies all
columns with dₓ ≤ K and their full improving neighbourhoods.
The reverse comparisons are certified as well. Use the cheaper
bracket in the rank bound above.

* Keep every column of degree at most two and take A empty.
  Solve by the two forests. The bracket costs Σₓ 1[dₓ ≥ 3].
* Keep all columns with dₓ ≤ 1. Among the columns with 2 ≤ dₓ ≤ K
  choose a subset Y to keep in addition. Contract the rows A
  seeing at least three members of Y. Maximise |Y| − (α/ρ)|A|
  by public search. In the reversed dual the kept columns form
  the basis and the improving graph transposes. Those with dₓ ≤ 1
  are private. Each surviving outsider has at most two improving
  neighbours in Y. Apply the shortcut and complement the answer.

The [third-clock inequality](../certificates/THIRD_CLOCK.md) on the
second graph, with Y chosen from the column side, bounds the maximum
by at least Σ_{2 ≤ dₓ ≤ K} exp(−α dₓ/(2ρ)). This is at least
Σ_{2 ≤ dₓ ≤ K} (3/5)^dₓ since α ≤ ρ and exp(−1/2) > 3/5.
Degrees in the clock proof can only decrease when it drops constraints.

The better cost is at most 22/147 of the first plus 125/147 of
the second. Up to m(3/5)^(K+1) in total, the mixed charge is zero
at degrees zero and one. From degree two onwards it is

    [22 · 1[d ≥ 3] + 125(1 − (3/5)^d)] / 147.

This is bounded by f. At degrees two and three the numerators
are exactly 80 and 120. At higher degrees 40d exceeds 147.

## Choosing S before we know the degrees

The minimum of concave functions is concave. Thus f is increasing
and concave, starts at zero and stays below one. We can optimise
against **any** such public rational degree cost with a fixed
cutoff K, paying that cost on min(K,d). Truncating f understates
the cost by at most (3/5)^K per column.

Use L ≥ max(1,4/ε) independent replicas per column. In each replica
hash each incident proposal independently and uniformly to one
of K²L buckets. Each bucket has the key of its column. Charge
f(min(K,number of occupied buckets)) averaged over replicas.
A bucket is occupied if a retained row has an improving edge to it.

For fixed S the first min(K,d) hits by label name hash distinctly
except with probability at most 1/(2L). If distinct, the truncated
cost is exact. Otherwise its underestimate is at most one. These
failure indicators are independent across replicas and columns.
For their sum Z(S), E 2^Z(S) ≤ (1+1/(2L))^(Lm) ≤ 2^m.
Sum over the 2^|B| masks and use Jensen to obtain
E max_S Z(S) ≤ n. Thus even the chosen score gains at most n/L
in expectation from collisions.

Optimise the sketch by [submodular pivot descent](../batches/SUBMODULAR_PIVOT.md)
as in [capped costs](TRIPLE_PATHS.md). Use one label per bucket
with the original tie break against rows. A retained row requires
buying each bucket it hits. Negative row benefit plus ρ times
the average truncated cost on bought counts is submodular by
decreasing increments. The one-sided bounds are at most one.
There are at most (1+K²L²)n labels. Set the descent accuracy for
expected loss εn/4. Extra purchases can only worsen the cost.
The sketch always favours the true optimiser at least as much as
its actual score. Adding the four errors proves the h(B) guarantee.

## Back to paths

Since 40/147 < 3/11, we can replace f by min(1,3d/11) for a weaker
benchmark. In the doubled graph use capacity eleven per head and
tail and capacity three per arc. The [flow and matching proof](TRIPLE_PATHS.md#from-cuts-to-paths)
applies with three parallel copies of each arc. Hence

    p = max_A [11|A| − Σₓ min(11,3dₓ(A))].

For complementary references at density one half the doubled
network splits into two parts. Their deficits sum to at most
22(h(B)+h(Bᶜ)). Draw one reference fairly and halve ε to get (1).
The sharper constants give 147 covers with reuse 40 by the same proof.

More generally take the union of improving arcs over any public
law of bases with uniform row marginal ρ. For every head set A,
use S = A ∩ B in each reference. The union degree dₓ(A) dominates
the local degree, and x is a column with probability 1−ρ. Thus

    E_B h(B) ≥ ρ(1−ρ) max_A [|A| − Σₓ f(dₓ(A))].

In particular on [critical priors](../prediction/CRITICAL_DENSITY.md)
the expected maximum on the right must be o(n). For any possibly
hidden A whose predecessor set N has E[|N|−|A|] = o(n), this implies

    E Σ_{x∈N} (3/5)^dₓ(A) = o(n).

Indeed subtract the ordinary deficit and use 1−f(d) ≥ (125/147)(3/5)^d.
Almost every predecessor of any such tight set must therefore
have diverging degree into it. The test still allows very dense
exchange graphs. A universal construction forcing a linear deficit
remains open.

## Checks

[Lean](../../LinearMatroid/GeometricPaths.lean) verifies the cheapest
cocircuit implication given the individual span tests, the redirection
through the contracted outsider, and the mixed cost bounds for every
degree. The choice of private rows, full algorithm and path and
probability arguments remain written proofs.

The [checker](../../scripts/check_geometric_paths.py) runs the private
shortcut with the two-forest prototype on every order of every binary
rank-three identity presentation with two extra columns, plus seeded
larger binary and Vámos examples. Of 15,680 cases, 11,750 met the
hypothesis and agreed with ordinary greedy. Among these, 3,057 had
several private neighbours of one outsider and 2,400 had an outsider
with more than two improving neighbours.
