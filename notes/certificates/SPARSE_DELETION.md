# Removing vertices to leave a tractable graph

[Exempting safe columns](STAR_ODDS.md) reduces the symmetric deletion factor to 1.455 for column degree two.

Suppose deleting a reference rows and b outsiders would leave at most
two improving exchanges per outsider. We can find a deletion costing
at most

    a + b + √(ab) + εn

in expectation, using expected linear comparisons for fixed ε > 0.
This improves the [star bound](STAR_DELETION.md) of 3a+b+εn when
b < 4a and a > 0. We can run both and keep the better result.

The same new guarantee works for **any prescribed sparse class closed
under taking subgraphs**. The key is to solve an exact weighted problem
on the part of the graph we learn. A vertex likely to be removed anyway
should be cheap in that problem.

## The graph theorem

There are n vertices. Each public row-column pair proposes that the
row is cheaper. The active graph H consists of the wrong proposals,
with a fixed tie break. Let K be a decidable family of edge sets on
these vertices, containing the empty set and closed under removing
edges. Each member has at most Cn edges for a fixed integer C ≥ 1.
Deleting a vertex erases its incident edges. Ignore isolated vertices.

For fixed positive rational λ, assign α = λ to rows and α = 1/(4λ)
to columns. More generally allow public nonnegative bounded rational
αᵢ satisfying 4αᵢαⱼ ≥ 1 on every proposal. For any fixed order the
algorithm always leaves a graph in K and satisfies

    E number deleted ≤ min_B Σᵢ (1+αᵢ) Bᵢ + 6n/d,                 (1)

where B is any feasible binary deletion vector and the integer d ≥ 2
is at least 1+max αᵢ. The expected number of comparisons is
O(d⁴ n log(2+Cd²)). Other work can be exponential.

Taking λ = 1/2 gives a factor 3/2 on total deletions. Taking the
infimum over λ gives the opening bound since inf(λa+b/(4λ)) = √(ab).
To implement this without knowing a,b, normalise them by n for n > 0.
The open sets λx+y/(4λ) < √(xy)+ε/2 for positive rational λ cover
the compact unit square, including its axes. Use a finite subcover
depending only on ε, run all those choices with 6/d ≤ ε/2 and
take the smallest output. One can find such a list by enumerating
rational lists and checking the inequality by real quantifier
elimination for rational ε. The empty input is trivial.

## Algorithm

Put τ = 1/d, t = 1−τ, η = 1/(4d³) and p = 1/(4Cd²). Initially
all prices zᵢ are zero. Repeat d⁴ rounds with fresh coins.

1. Keep proposals with zᵢ+zⱼ < t. Thin these independently at rate p
   and run the [pivot scan](PIVOT_COVER.md) on the thinning. Its
   victims V cover all thinned active edges.
2. Learn the graph F of **all** kept active edges outside V, including
   those missed by thinning. Use [graph correction](../batches/BUCKET_GRAPH.md).
3. Compute the following probabilities and find a deletion D putting
   F in K that minimises Σᵢ∈D (1−Lᵢ). Exhaustive search is allowed.

       Lᵢ = min(1, αᵢ zᵢ / (t−zᵢ))    if zᵢ < t,
          = 1                          otherwise.

4. Delete V and D. Also delete every row with Lᵢ ≥ s and every column
   with Lⱼ > 1−s. Save the cheapest such union over thresholds 0 < s < 1.
   Testing the open intervals between breakpoints suffices for the bound.
5. Set hᵢ = αᵢ + Lᵢ − 4d 1[i ∈ V]. Replace zᵢ by zᵢ−ηhᵢ clipped to [0,1].

Return the smallest saved union. Its entire surviving graph is known.

To see feasibility, take any omitted pair with zᵢ+zⱼ ≥ t. If neither
probability is one, both prices are positive and

    Lᵢ Lⱼ = αᵢαⱼ zᵢ zⱼ / ((t−zᵢ)(t−zⱼ)) ≥ 1/4.

Thus Lᵢ+Lⱼ ≥ 1 in all cases. Every threshold removes at least one
endpoint, even at equality. All remaining active edges belong to F
and survive D, proving the claim by closure.

Condition on the past. For a fixed V missing m kept active edges,
the chance it covers the thinning is at most exp(−pm). A union bound
over 2ⁿ sets and integration give E|F| ≤ (n ln 2+1)/p, even though
V is chosen adaptively. The graph correction bound and concavity
give expected O(n log(2+Cd²)) comparisons per round.

## The cost calculation

Fix B before the coins. For a uniform threshold the extra probability
at each vertex is Lᵢ unless already deleted. Since B works on F,
the cost c of the saved union satisfies

    c ≤ |V| + Σᵢ Lᵢ + Σᵢ∈D (1−Lᵢ)
      ≤ |V| + Σᵢ [Lᵢ + (1−Lᵢ)Bᵢ].

The choice of odds ensures tL ≤ (α+L)z, including at saturation.
Hence L ≤ (α+L)z+τ. Rearranging gives the crucial coordinate bound

    L + (1−L)B ≤ (1+α)B + (α+L)(z−B) + τ.                      (2)

For the victim term use the [edge charge](STAR_DELETION.md#why-the-updates-work).
Given the thinning, the pivot scan gives symmetric edge masses equal
to the probabilities of taking the opposite endpoint. Their incident
sums are victim probabilities. Each thinned active edge has price sum
below 1−τ and benchmark sum at least one unless B leaves it. Summing
the edge inequality there, then averaging over thinning, gives

    τ E|V| ≤ 4 E Σᵢ∈V (Bᵢ−zᵢ) + 4pCn.

Indeed B leaves at most Cn active edges, each sampled with probability
at most p and mass at most one. Multiply by d and use 4dpC = τ.
With W = Σᵢ (1+αᵢ)Bᵢ, equation (2) now gives

    E(c−W) ≤ E[h·(z−B)] + 2τn.

The slope α+L changes each round, but |hᵢ| ≤ 4d throughout.
For Φ = ‖z−B‖² the clipped update satisfies

    Φ' ≤ Φ − 2η h·(z−B) + 16η²d²n.

Consequently d E(c−W) ≤ 2d⁴ E(Φ−Φ') + 4n. Sum over the rounds
and use Φ initially at most n and finally nonnegative. The smallest
cost is at most the average, giving (1).

## Matroid consequence

Use the fundamental exchanges of a reference basis of rank r.
For fixed w, allow each connected component independently to have

* column degree at most two,
* row degree at most two, or
* treewidth at most w.

This family is closed under edge removal and C = max(2,w) suffices
(a graph of treewidth w is w-degenerate). Contract the removed rows A
and delete the removed outsiders X. The surviving reference basis
has exactly the surviving improving edges. Split at
[improving components](../exchanges/IMPROVING_CUTS.md), then use the
[predecessor forest solver](../graphic/PREDECESSOR_FOREST.md) in the primal
or the dual with reversed weights, or the
[treewidth solver](../exchanges/EXCHANGE_BOUNDARY.md). This costs expected O(n)
comparisons for fixed w.

If J is the residual optimum, J ∪ X contains all winners after
contracting A, since restoring outsiders preserves rejections.
The [majority margin](MAJORITY_CORE.md) is r−|A|−|X|. Thus the
[sufficient condition](STAR_DELETION.md#turning-a-deletion-into-progress-on-arbitrary-matroids)
can use E min(a+b+√(ab)) ≤ (1−δ)r for this mixed family instead.
Finding such a reference basis on every required dense minor is open.

For a separation at a fixed reference basis take r = 20h, h ≥ 2,
and the rational representation [I | T]. Set the diagonal of T to
2r and off-diagonal entries to one if either index is among the
first 6h, zero otherwise. T is invertible by strict diagonal dominance.
Put all T labels before I. The diagonal matching defeats the ordinary
cover bound. To leave column degree two, if three exceptional rows
remain then all columns must go. If fewer than three rows remain
then 3a ≥ r. Otherwise at least 6h−2 exceptional rows and all 6h
exceptional columns must go, giving 3a+b ≥ 24h−6 ≥ r. Transposition
gives the same obstruction for the reverse test. Deleting the first
6h rows and columns leaves just a matching. The new bound is
18h+εn, giving positive expected margin for ε < 1/20. This separates
guarantees at I only. Guessing T solves this particular instance.

## How much further can this rounding go?

Consider the slack-free version of (2) with any slope u and removal
probability L at price x. The two bits force L ≤ ux and u(1−x) ≤ α,
hence L(1−x) ≤ αx. At complementary prices x+y = 1, the two
probabilities must sum to at least one to cover the pair. For row
and column surcharges α, β take y = 2αx with α positive. The row
probability is at most 1/2, so 1/2 ≤ βy/x = 2αβ. A zero surcharge
also fails by taking the opposite price sufficiently small.
Thus 4αβ ≥ 1 is necessary for this coordinate argument. Improving
the symmetric factor 3/2 requires going beyond these inequalities.
This is no lower bound on comparisons.

[Lean](../../LinearMatroid/SparseDeletion.lean) proves the capped odds bounds,
pair coverage, (2), the update magnitude and the local tradeoff,
complementing the [descent arithmetic](../../LinearMatroid/StarDeletion.lean).
The probabilistic algorithm and matroid application remain written proofs.
Run `python3 -B scripts/check_sparse_deletion.py` for exact small graph checks of
feasibility and the weighted search inequality with column degree two.

See [the reference neighbourhood obstruction](../pivots/REFERENCE_BALL.md) for a limit on the attainable margin.
