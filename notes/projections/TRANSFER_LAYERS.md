# Optimally reuse a transcript for directed transfers

[Distance to a dominating basis](MERGE_DISTANCE.md) equals the worst separate distance over compatible orders. A single change after a merge can force a full rank of new comparisons even for spanning trees.

Suppose some comparisons have already been made. Give each certified
strict comparison an arrow from dearer to cheaper and a positive
integer reward d on each arrow. Start with a fractional basis v.
Use as much nonnegative flow as desired on each arrow, subject to
one condition. The final vector

    c = v + inflow − outflow

must be a fractional basis. Flow through an intermediate vertex
earns rewards on both edges. The transfers are simultaneous and we
do not require feasibility in arbitrary serial order. Let W be the
maximum total reward. This is an unweighted calculation in the
comparison model once the transcript and rewards have been chosen.

**Theorem.** W is exactly the least sum of rank slacks over a
layering respecting all the comparisons. More precisely give each
label x a nonnegative integer h_x with minimum zero, and require
h_y ≥ h_x+d_xy on every arrow x → y. Then

    W = min_h Σ_{j≥1} [r(L_j) − v(L_j)],    L_j = {x : h_x ≥ j}.

At optimality c fills every layer prefix and every used arrow has
exactly its prescribed height difference. For unit rewards this
means used transfers are between consecutive levels. If v is on a
1/q grid, one can use flows on the same grid, with at most n−1
positive edges.

## Proof

For each layer prefix the net inflow is at most its initial slack.
Summing counts each flow unit at least its reward. This proves the
upper bound.

For equality introduce real multipliers h on the final mass equations.
Add the following term to the maximised reward

    h·(c − v − inflow + outflow).

With this convention the supremum over nonnegative flows is
finite exactly when every prescribed difference holds. The remaining
dual objective is max over bases B of h(B)−h·v. Finite LP duality
applies since the zero flow works and the acyclic graph bounds all
flows by the total initial mass across any cut of a topological order.
Translate h to minimum zero. A greedy basis in decreasing h fills
every upper level set, so the objective is the integral of its slack
over real levels.

Round each height to floor(h_x+u) with a common uniform u in [0,1).
Every difference constraint survives. The same greedy basis still
maximises the rounded heights, hence the expected dual objective
is unchanged. Some integer solution attains the minimum. Equality
in the upper bound now gives both optimality assertions.

For the flow grid take an optimal extreme point in the flow variables.
Group labels by identical membership in all tight sets of c. The net
flow required at each group is on the grid, because its final mass
is integral by the [group argument](DIRECTED_ROUNDING.md#the-algorithm).
After identifying vertices of each group, the positive flow edges
form an undirected forest, counting loops and parallel edges as
cycles. Otherwise perturb around a cycle in both directions with
the appropriate signs. All group totals stay fixed, hence so do all
tight constraints. Sufficiently small perturbations preserve the
remaining inequalities and positivity, contradicting extremality.
Peel leaves to recover the grid statement.

## From the fractional optimum to a basis

Apply [directed rounding](DIRECTED_ROUNDING.md) to c. Every queried
pair lies in one h level, since the level prefixes are tight. The
output B is optimal for the artificial heights and retains the
movement on every prefix of every order consistent with the enlarged
transcript. In particular, for unit rewards and an all-half start,
take the half-integral optimum above. If the positive flows decompose
into m paths carrying half a unit each from net sources to net sinks,
there are exactly n−2m half coordinates left. We need only n/2−m
additional comparisons. Such a decomposition always exists by
splitting flow in half units and continuing through transshipment
vertices. Pair each path's endpoints by transitivity and adjoin the
new pairs. We have a basis of the cheaper endpoints of a perfect
matching certified by the enlarged transcript.

For a strict compatible order π let Aπ(v) be the sum of r(X)−v(X)
over its nonempty cheap prefixes X. Take d_xy to be any positive
integer lower bound on the position difference on every compatible
order, for example one plus the number of labels known strictly
between y and x. Then

    Aπ(B) ≤ Aπ(v) − W − Σ t,

where t ranges over the amounts moved by the new comparisons.
Each old flow unit crosses at least its promised number of prefixes
and each new transfer crosses at least one. Thus one preparation,
without knowing the actual positional gaps, gives expected
O(n + Aπ(v) − W) additional comparisons for exact optimisation by
[prefix repair](../repair/PREFIX_REPAIR.md). At a complete transcript
with unit rewards W = Aπ(v). An empty transcript has W = 0.

This is an exact dual for the additive transfer objective. It does
not bound the remaining area by O(n) on arbitrary transcripts.
Counting distance can reward a single long path. The [Hall score](FACE_FLOW.md)
instead measures what survives possible further improving transfers.
The two objectives should be distinguished when choosing comparisons.

[Independent grid searches](../../scripts/check_transfer_layers.py)
agree on 7,290 four-label problems, using the uniform half start
and rewards zero (edge absent), one or two on each possible comparison
consistent with the fixed order. The duality proof is mathematical.
