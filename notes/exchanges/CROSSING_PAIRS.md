# Deleting a vanishing fraction can destroy every disagreement pair

[Witnesses on several chains](CHAIN_BARS.md) restore linear loss
when one surviving graph is a matching and cross-component exchanges
at the other basis are certified through a bounded number of sorted lists.

Take two strict weight orders P,Q on a matroid. At each optimum
draw the feasible exchanges whose comparison reverses in the other
order. Without deletions we can [match all disagreements](DOT_CELLS.md)
by inversions whose endpoints are connected in **both** graphs.
Can we still match all but O(k) after deleting the same k vertices
from the two graphs, choosing a fresh matching after seeing the damage?

**No, even for binary matroids.** We can lose Ω(k log k / log log k)
pairs. Each remaining graph can be a perfect matching, with no common
edge. Even dropping the inversion requirement and allowing arbitrary
walk lengths recovers zero pairs. The known [upper bound](PAIR_BUDGET.md)
when one surviving graph is a matching is O(k log k).

This rules out charging exceptional labels at constant cost in this
two-order argument. It gives no comparison lower bound for finding
the optimum. For example, with a promise of just the two orders,
one comparison distinguishes them. The [one-order result](ROBUST_CELLS.md)
with one basis listed first also survives.

## Why crossing rectangles help

Use the [rectangle construction](RECTANGLE_PAIRS.md#the-rectangle-rule).
Here are the facts we need. A binary matrix on n rectangles has
diagonal ones. An arrow i → j denotes permission for an off-diagonal
one. It requires either

* F, with i strictly below j and not strictly to its right, or
* D, with i strictly left of j and not strictly above it.

If the matrix has rank r, the construction gives complementary optimal
bases of size d = 2n+r. Delete k = 2r exceptional labels from the two
graphs. On the remaining labels one matching joins equal copies of
each index, the other joins opposite copies. Thus d pairs are lost.

The earlier example used two crossing bars and two recursive copies.
Each copy cost r new coordinates, and the bars together cost another r.
The trick is to get **arbitrarily many bars for that same additional r**.
Every two bars get an indirect connection through a recursive copy.
After eliminating the copies all the bars have identical equations.

## Geometry of one step

Start with a fitting matrix M = EV on n rectangles, with E of full
column rank r and V of full row rank r. Choose b = m+1 ≥ 2 bars
centred at the origin. Bar i, for 0 ≤ i ≤ m, has half-width 4i+1
and half-height 4(m−i)+1. Give each bar r nearly coincident copies.
For each 0 ≤ j < m put tiny copies of the entire old layout at

    SEⱼ = ( x, −y)       NWⱼ = (−x, y)
    x = 4j+3             y = 4(m−j)−1.

Rescale each copy to fit within distance less than 1/4 in each
coordinate. Perturb bar endpoints by less than 1/4 to make all
endpoints distinct. These changes preserve every strict gap used below.

For i ≤ j < k, the SE group lies right of bar i within its vertical
span, and below bar k within its horizontal span. The NW group is
opposite. Thus these matrix blocks are permitted.

| From | To | Block | Rule |
|---|---|---|---|
| bar i, i ≤ j | SEⱼ | V | D |
| SEⱼ | bar j+1 | E | F |
| bar k, k > j | NWⱼ | V | F |
| NWⱼ | bar j | E | D |

Put I on the bars and M inside each recursive group. Leave all
other entries zero. In particular, the point groups do not need
direct matrix entries between them.

## Rank calculation

Write vᵢ for the r input coordinates of bar i. For each group g
with input u_g write z_g = V u_g. The group output is E times

    sⱼ = z_SEⱼ + v_{j+1}       or       tⱼ = z_NWⱼ + vⱼ.

Compress all group outputs to these vectors. Bar i should output

    vᵢ + Σ_{j≥i} z_SEⱼ + Σ_{j<i} z_NWⱼ.

We can reconstruct this as

    (Σ_k v_k) + Σ_{j≥i} sⱼ + Σ_{j<i} tⱼ.

Indeed the two suffix and prefix sums together include every bar
except i exactly once. In characteristic two all those contributions
cancel. We only need the same r bits of total parity for every bar.
This proves the upper bound in

    n' = 2(b−1)n + br,       r' = (2b−1)r.

It is exact. All compressed vectors and the shared parity can be
set independently since V is onto. They can also be recovered from
the outputs since E is injective and any bar then gives the parity.

**Even changing every permitted entry cannot lower this rank.**
Inductively choose r acyclic indices inside each group in the full
permission graph, and take the r rectangles of bar zero. Order the
NW groups by decreasing j, then bar zero, then the SE groups by
increasing j. This respects all arrows between selected groups.
In particular NW and SE have no arrows between them since one lies
strictly above and left of the other. The bar rectangles overlap.
This gives a triangular principal matrix of size (2b−1)r over any
field. The induction starts with one rectangle.

## Choosing the branching numbers

Start with n₀ = r₀ = 1. At step h → h+1 take b = h+2. Induction gives

    r_h = 3 · 5 · ... · (2h+1),       3n_h = (h+3) r_h,
    d_h / k_h = 3/2 + h/3.

Thus the exceptional fraction tends to zero. Since log k_h is
Θ(h log h) by considering the last half of the factors, the loss
is Θ(k_h log k_h / log log k_h). To obtain a lower bound for an
arbitrary large budget k take the largest h with k_h ≤ k and use
floor(k/k_h) disjoint copies. They use more than half the budget
and h is still Θ(log k / log log k). Additional deletions can only
remove connections.

There is a limit to tuning b alone. Writing T = n/r, its increment
at one step is (b−T)/(2b−1) ≤ 1/2. To reach a large final value L,
consider the last visit to T ≤ L/2. After crossing that threshold
at least L−1 more positive increments are needed. Each requires
b > L/2 and multiplies rank by more than L−1. Thus log r is
Ω(L log L) for any sequence in this recurrence.

## Verification

[Lean](../../LinearMatroid/CrossingPairs.lean) checks the strict
coordinate gaps, parity reconstruction for arbitrary branching,
the exact size and loss identities, and violation of every constant
bound for the recurrence. The matrix rank argument, lifting to a
matroid and asymptotic estimates are written proofs.

[The checker](../../experiments/crossing_pairs.py) constructs actual
matrices and both orders, measures binary ranks, inverts the full
basis matrix and checks every exchange. For branches 2,3,4,5 it finds
n = 2205, r = 945, d = 5355 and k = 1890. Each surviving matching
has 4410 edges. The two share none.
