# Comparing rival bases again

Take any two still possible greedy answers B,C. Put X = B − C,
Y = C − B and d = |X|. We want d comparisons pairing X perfectly
to Y. Avoid any bipartite graph F of already known comparisons
across these shores. We may choose the direct queries, their
transitive closure, or anything in between.

For a mask A let

    s(A) = 2 rank(A) − |B ∩ A| − |C ∩ A|.

Form J by adding all length-three walks in F and then removing F
itself. Let j(A) be the matching number of the edges of J split by
A (exactly one endpoint in A). There is one distribution on perfect
pairings avoiding F for which, simultaneously on the supplied masks,

    E #pairs split by A ≤ 17 L s(A) + (L+1) j(A).             (1)

Use L = 1 for unions of prefixes of two given orders, 60√k for k
chains, or O(log^(3/2)(2d)) for all sets, as in the
[envelope theorem](RIVAL_ENVELOPE.md). Use a uniform upper bound
through size 2d. Skip empty differences. **The masks need not be
ideals.** All structural search is free in the comparison model.

This recovers the sorted-list theorem because J is empty on disjoint
bicliques. More generally only the missing corners of three-edge
paths matter, even in huge connected components. For example if F
is a long alternating path, a cut between two consecutive vertices
splits at most three edges of J.

## The local discount

Contract common winners and delete common losers as in the envelope
theorem. Fix nonnegative mask prices and use its notation D for
weighted separation distance, c for total membership price and S
for combined weighted deficits in the minor. Use assignment costs

    D(x,y) − η(x,y)    on pairs outside F,
    η(x,y) = (L+1) D(x,y) on J, zero otherwise.

Negative costs are fine. An inversion matching exists, so the
assignment dual has optimal scores a,b with

    a(x) + η(x,y) ≤ b(y) + D(x,y)    outside F.

We show that the same envelope proof bounds the **discounted**
optimum by 17 L S. Here are the details of the only change, the
claim that opposite marks of one tag cannot be paired.

Use its upper and lower envelopes and form the conflict graph on
extremal witnesses. A conflict uv has a(u) > b(v)+D(u,v), hence
belongs to F. Every upper witness x has a(x) equal to the upper
envelope at x, since strict domination at x would imply strict
domination everywhere by the triangle inequality.

**Shortcut.** Every two opposite witnesses x,y in one conflict
component are adjacent in F. Induct on odd path length. A single
edge works. For a path ending in v,u,y, induction gives xv in F,
so x,v,u,y is a three-edge walk in F. By contact with the upper
envelope and the last conflict,

    b(y) < a(u) − D(u,y) ≤ a(x) + D(x,y).

If xy were outside F its discount would be at least 2D(x,y),
contradicting dual feasibility. This argument also works at zero
distance.

At threshold θ let p_z = L(θ−c(z)). A marked x has a(x) ≥ p_x
and conflicts with its lower witness v. A marked y has b(y) < p_y
and conflicts with its upper witness u. For equal tags, u,v lie
in one conflict component, so the shortcut gives uv in F. Again
x,v,u,y is a three-edge walk. Now

    b(y) < p_y ≤ p_x + L D(x,y) ≤ a(x) + L D(x,y).

An allowed xy would get the full discount (L+1)D(x,y), impossible.
This is why the argument covers marks that are not witnesses.

The [cut and integration argument](RIVAL_ENVELOPE.md#a-cut-pays-for-excess-marks)
now applies unchanged. In particular the inversion matching within
each tag avoids F because both scans respect every edge of F.
Restore the discounts on a minimum discounted matching. Its J edges
split by A form a matching of size at most j(A), so their total
refund is at most (L+1) times the priced sum of j(A). Returning to
the original deficits can only increase the bound. Finite minimax
on the excess over (1) gives the simultaneous statement.

## Several adaptive batches

Start with no queries. Each round choose any two possible answers
using the history and compare a pairing drawn by (1), taking F to
be all earlier **direct** queries across their differences. This
never repeats a query. If a comparison follows by transitivity we
can record its answer for free. To require every pair to be unknown
even by inference, use the closure in (1), with its own j(A).

Write Q for all recorded edges before a round, and Δ for the
maximum degree of F. Any matching of split J edges can be charged
to split F edges by selecting one three-edge witness walk per pair.
A split outer edge can receive at most two charges, one per endpoint.
A split middle edge receives at most Δ since each charging pair uses
a distinct X neighbour of its Y endpoint. Thus

    j(A) ≤ (Δ+2) #split Q.

Alternatively take a minimum vertex cover of the split F edges.
Every split walk has an endpoint in the closed F-neighbourhood of
that cover, giving (Δ+1) times the split F matching number by König.

Let T_i count recorded pairs split by a fixed A after i rounds.
Since Δ ≤ i, with the next two answers chosen before drawing,

    E[T_{i+1} | history] ≤ [1+(L+1)(i+2)] T_i + 17 L s_{i+1}(A).

For a fixed number of rounds and fixed k this gives O(Σ E s_i(A))
expected total crossings on every mask in the k chains, with
constants independent of matroid size. The answers can change every
round. For instance if all chosen bases miss at most b true winners
and a supplied mask is a true prefix, its deficit per answer is at
most b. A bounded number of batches then crosses it O(b) times in
expectation for fixed k. The family must be supplied in advance,
even though the choice of which mask to analyse need not be.

This is a locality guarantee. The recurrence grows quickly with
round count, and survival of a pair of answers after a batch is
possible. We still need a rule that turns comparisons into progress
towards one answer.

[ThreeHop.lean](../../LinearMatroid/ThreeHop.lean) checks the
odd-path induction, the marked endpoint implication and congestion
arithmetic. The dual construction, integration, combinatorial
charging and adaptive application are written arguments.
