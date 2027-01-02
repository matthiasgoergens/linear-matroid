# Exempt columns that cannot complete a star

Fix a public bipartite graph on n labels. An edge is active if its
column is cheaper than its row in a strict order. Let OPT be the
fewest vertices whose removal leaves active degree at most two at
every surviving column. For every fixed ε > 0 we can always return
a feasible deletion with

    expected size ≤ 1.455 OPT + εn

using expected O_ε(n) comparisons on every order. Structural work
can be exponential. The earlier [sparse deletion](SPARSE_DELETION.md)
bound pays 1.5 OPT in the balanced case and still helps with
asymmetric benchmarks and more general residual graph families.

The key is that the repair need only hit stars **after** rounding.
For small row thresholds a surviving column can be guaranteed safe
even if we undo its repair deletion. This saves part of the fee for
each benchmark column and escapes the
[coordinate obstruction](SPARSE_DELETION.md#how-much-further-can-this-rounding-go).

## A round

Use [star deletion](STAR_DELETION.md#algorithm) steps 1 and 2
unchanged. For integer d ≥ 2 take τ = 1/d, t = 1−τ. Vertex prices
z start at zero and remain in [0,1]. Keep proposals of price sum
below t. Thin at rate 1/(8d²), run the pivot scan, learn all kept
active edges outside its victims and add a maximal disjoint family
of active stars of total price below t to the victims. Each star
consists of a column and three neighbours. Call the resulting set U.

Normalise prices to u = min(1,z/t). For analysis draw a threshold
s in (0,1) with continuous distribution function

    F(v) = min(1, a v/(1−v)),     a = 91/200,    F(1) = 1.

Remove U, rows with u ≥ s and columns with u > 1−s. All remaining
edges are known since their original price sums are below t.
A surviving column with x = 1−u cannot be in a surviving star
when 3s ≤ x. Indeed the three row prices would sum to less than
3s in normalised units. The whole star would cost less than one,
contradicting maximality. Call such columns exempt.

For each vertex use the following probabilities, ignoring U.

| Vertex | Threshold deletion p | Repair fee f |
| --- | --- | --- |
| Row | F(u) | 1−F(u) |
| Column | 1−F(x) | F(x)−F(x/3) |

Compute a minimum fee deletion D hitting all stars of the known
kept graph outside U, using enumeration. For the chosen threshold,
also remove D **except exempt columns**. Any remaining star would
have survived the threshold and avoided U, so its column could
not be exempt. Hence it would avoid D entirely, a contradiction.

Save the cheapest output over open intervals between all breakpoints
u for rows and x/3,x for columns, including endpoints 0 and 1 in
the partition. This uses no random real numbers. For any feasible
benchmark bit vector B, its restriction repairs the known graph.
So the saved cost c satisfies

    c ≤ |U| + Σ p + Σ_{i in D} fᵢ ≤ |U| + Σ (p + f B).

## Why the discount works

Set h = 1+a−f separately at each vertex. We claim p ≤ h u.
For rows this is F(u)(1−u) ≤ a u. For columns we need

    1−F(x) ≤ (1+a−F(x)+F(x/3))(1−x).

The saturated case F(x)=1 is immediate. Otherwise substitute
F(x)=a x/(1−x) and F(x/3)=a x/(3−x). Clearing denominators gives

    200 x(1−x)(3−x) ≤ 91 [x²(3−x) + 3(1−x)²].

With v = x−1/2 the right minus left is

    (73v−1)²/8 + (909.5 − 291v − 5329/8) v² ≥ 0.

Now t p ≤ h z and p ≤ 1 imply

    p + f B ≤ (1+a) B + h (z−B) + τ.

Use update direction g = h − 4d 1_U and clip z − g/(4d³) to
[0,1]. The unchanged [victim and star charge](STAR_DELETION.md#why-the-updates-work)
bounds E|U| by 4d E Σ_{i in U}(Bᵢ−zᵢ) + τn conditional on the past.
Thus

    E[c − (1+a)|B|] ≤ E[g · (z−B)] + 2τn.

Since |gᵢ| ≤ 4d sum the squared distance inequality for projection
onto the unit cube. Over d⁴ rounds the initial potential costs at most 2d³n **once**
and the quadratic update costs at most 2n/d each round. Including
the 2τn term gives at most 6n/d above the benchmark on average.
Take d ≥ 6/ε and return the best round. The sampling and graph
correction costs are unchanged from star deletion.

## Consequence for matroids

At a reference basis of rank r, take the fundamental exchange graph.
Contract removed rows and delete removed columns. Two
[predecessor forests](../graphic/PREDECESSOR_FOREST.md) solve the
residual instance. By [the margin calculation](SPARSE_DELETION.md#matroid-consequence)
the expected majority margin is at least r − 1.455 OPT − εn.
A reference with this margin linear on the required dense minors
would suffice for linear comparisons in general. We have no such
universal choice.

For a separation use the same [matrix construction](SPARSE_DELETION.md#matroid-consequence)
with r = 100h and 34h exceptional indices. In [I | T] over the
rationals use diagonal 2r in T, with off-diagonal entry one if
either index is exceptional and zero otherwise. Put T before I.
Deleting the exceptional rows and columns leaves a matching, so
the new margin is at least 1.06h − εn.

In contrast the earlier a+b+√(ab) bound for deleting a rows and
b columns to column degree two cannot guarantee a linear margin
here. With at most two remaining rows it costs at least r−2.
With at least three rows all exceptional columns must go. Unless
all columns go, at most two exceptional rows may remain, giving
cost at least 3(34h−2). The transpose is identical. This separates
the two estimates for this target at I. T itself is an easy optimum.

## Verification

[Lean](../../LinearMatroid/StarOdds.lean) proves the cubic, column
inequality, exemption test and normalisation charge. The existing
[descent lemmas](../../LinearMatroid/StarDeletion.lean) apply unchanged.
The algorithm and probabilistic composition are written proofs.
[The checker](../../scripts/check_star_odds.py) enumerates threshold
intervals with rational masses, testing feasibility and the fee
bound after the victim step.
