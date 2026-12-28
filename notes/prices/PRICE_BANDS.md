# Guaranteed price bands from comparisons

Minimise with distinct weights. There are two different uncertainties.
Even with all weights known the optimal LP dual need not be unique.
With only comparison outcomes known, even the endpoints can be uncertain.
We can bound both with order information.

## A price that has the same meaning in every matroid

For x, sweep the other labels from cheap to dear. Write τ_x for the
first weight at which the swept set spans x. Use minus infinity for
loops and plus infinity for coloops. Then

    x wins iff w_x < τ_x.

Changing x's own weight never changes τ_x. If B is the optimum, for a
loser this threshold is the largest weight of an exchangeable winner.
Indeed the greedy winners span each swept prefix, and to span x they
must contain the other members of its fundamental circuit. For a winner
use the reversed dual greedy rule on the other weights. This gives the
smallest weight of an exchangeable loser.

## Which LP?

Use the basis polytope in rank form with total r, subset bounds and
explicit box constraints 0 ≤ z_i ≤ 1. Keep the redundant upper bounds
even on nonloops. For the total equality use a free multiplier λ and
for the subset upper bounds use nonnegative y_A. Define

    p_i = λ − ∑_{A containing i} y_A.

Minimising the Lagrangian over the box gives the dual objective

    r λ − ∑_A rank(A)y_A + ∑_i min(0,w_i−p_i).

These are cumulative prices, **not** individual subset multipliers.
They depend on the LP convention. No matroid dualisation is needed to
define them.

**Projection theorem.** The set of optimal p is exactly the solutions of

    p_b ≥ w_b   for b in B,
    p_e ≤ w_e   for e outside B,
    p_b ≤ p_e   whenever B − b + e is a basis.

Necessity follows from equality in the dual bound. The box minimisation
gives the first two inequalities. A positively priced constraint must be
tight at B. If a tight set contains e it must contain every exchangeable
b, or the exchange would exceed its rank. This gives the third inequality.

For sufficiency take λ to be the largest p (the empty problem is trivial).
At each distinct price below λ, give the corresponding sublevel set the
gap to the next distinct price as multiplier. This telescopes to p.
Every such sublevel set is tight because each outsider in it is spanned
by the basis members in it, by the exchange inequalities. The box is
minimised at B, proving dual optimality.

In particular the exact coordinate range of p_x is the closed interval
between w_x and τ_x, with infinite endpoints interpreted as unbounded.
Every finite point is attainable by changing only p_x from p = w.
The coordinate ranges are not a Cartesian product. For instance even
one exchange forbids putting the winner's price above the loser's.
For the root-only uniform quota, if one uses just that quota and the box,
the common price interval is instead [w_(r),w_(r+1)] at interior rank.
This illustrates why the formulation matters.

## A sample with certified error bars

If the other weights are bounded coordinatewise by l and u then

    τ_x(l) ≤ τ_x(w) ≤ τ_x(u).

At each cut lowering weights only enlarges the swept set, which can
only bring spanning forward. The bounds are attained for independent
closed boxes (allow ties in the sweep). With no information about an
unsampled label use formal extremal weights. The two endpoint sweeps
amount to contracting all unknown competitors or deleting them.
This recovers the [two filters](../sampling/SAMPLE_CUT.md). A particular mixed
minor's price may lie anywhere between the endpoints and need not
be close to the full price. To enclose every full LP price p_x, take
the hull of this threshold band and w_x, or its known interval.

### Exact bands under arbitrary comparison history

Keep the transitive closure of comparisons, written a ≺ b. For any
pivot label z, form two possible strict prefixes before z.

    E_z = {y : y ≺ z}
    L_z = {y : y ≠ z and not z ≺ y}.

Remove x from each when testing whether it spans x. These are the
smallest and largest possible prefixes. Both can occur. Each is a
down-set containing every predecessor of z and excluding z. Order
that down-set first, then z, then the rest, respecting the partial
order within each part.

* If E_z spans x, then τ_x < w_z in every completion.
* If L_z fails to span x, then τ_x ≥ w_z in every completion.
* Otherwise both outcomes are possible.

These two span tests use only free rank information. For any chain of
known pivots they give the exact extreme buckets containing τ_x across
consistent orders. Each endpoint is attainable separately. There is
no need to compute all the prices or even sort the sample.

Take z = x. Equality with the threshold is impossible for distinct
weights. Thus the same two tests recognise **every membership decision
implied by the entire comparison transcript**. For example, in rank
two uniform selection suppose a < x < d and b is incomparable with x.
Then the prefixes {a} and {a,b} give opposite answers. Learning x < b
certifies x without ordering b and d.

## What would count as sufficiently stable?

For a history H write U(H) for the labels where both outcomes remain
possible at their own pivots. Every other label can be fixed in a minor.
This set only shrinks as comparisons accumulate. A sufficient one-round
target on every residual instance of size n is

    expected comparisons ≤ c n,     E |U(H)| ≤ (1−δ)n

for uniform constants c and δ > 0. Then geometric summation costs at
most cn/δ in expectation. This criterion charges the bands that cross
the decisions we need. A wide interval entirely on the safe side costs
nothing. It includes the cost of obtaining the comparisons, including
any recursive sample solves.

A stronger diagnostic for a proposed release schedule is to keep old
comparisons, apply the two tests to each new minor, and count ambiguous
labels before the next round of comparisons. If the expected sum of
u log(1+u) over these counts u is O(n), sorting the residual at each
checkpoint gives the entire trace in linear expected comparisons.
With a linear static solver the sufficient sum is just ∑u. These
conditions are sufficient, not necessary. They do not yet give an
efficient schedule for arbitrary matroids.

[PriceBand.lean](../../LinearMatroid/PriceBand.lean) verifies the projection
of the exchange inequalities, monotonicity, box extremes and the exact
two tests for abstract down-set cuts. The LP derivation, extension of
cuts to linear orders and algorithmic conclusions are written proofs.
