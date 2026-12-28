# Losing rank once per nomination round

[Row contractions](ROW_ERASURE.md) can replace any passing
quotient at a sharp factor d in rank loss.

Suppose the reference rows have two-endpoint explanations except
for a hidden set of troublesome coordinates. Those same coordinates
might turn up thousands of times. How much do they cost?

**Theorem.** In [two-copy nomination](PREFIX_ROWS.md), fix a positive
integer d. For each polarity take any quotient Q of its original
matroid M, on the same labels. Thus every spanning relation of M
holds in Q. Suppose at every true prefix P, including the empty one,
all circuits on the original reference rows B in Q/P have size at
most d. Retain contracted elements as loops. Put h equal to the
**sum** of the two rank losses r(M) − r(Q).

With H = 1 + log* n and L = H log₂²(2H), an exact Las Vegas
algorithm takes expected

    O(d n + d h L)

weight comparisons, plus the cost of choosing the two reference
bases. Even d is optional. The quotients, h, prefixes and witnesses are
purely for analysis. The two quotients may be unrelated and depend
on the full input order. Using sorting as the terminal solver gives
the self-contained alternative O(d n + d h log(2+n)), assuming only
the shared set minima primitive.

In particular for fixed d the comparison bill is linear even at
h = O(n/L). The [earlier sum of maximum circuit sizes](PREFIX_ROWS.md)
can be superlinear here.

## A concrete promise for d = 2

On each side, suppose that for some hidden set Z of reference rows,
every label x is spanned by

* the actually cheaper labels,
* Z, and
* at most two other rows, chosen separately for x.

Then use Q = M/Z with Z retained as loops. The initial rows outside
Z are independent. At a prefix where the rows are independent
parallel classes and loops, a new winner either grounds a class or
joins two classes. Indeed choose a minimal explanation and extend
its endpoints to representatives of the classes. They form a basis,
and the fundamental support of the winner in that basis is exactly
its endpoints. Contracting the winner removes one basis direction
and leaves the dropped representative a loop or parallel to the
other endpoint. This proves the hypothesis by induction.

One can equally choose **one** explanation per arrival in the
original matroid and discard all but two endpoints from each into
one common Z. Only the union size matters. No upper bound is needed
on other minimal explanations.

For example take a single circuit of rank m = floor(n^(2/3)) with its
nonrow first, padded to n labels by parallel pairs and if necessary
one coloop. On the pairs choose any reference and in the dual use
the complementary reference everywhere. The big circuit alone costs
Θ(m²) in the maximum-size sum as it shortens at successive arrivals.
Contracting m−2 of its original rows suffices here, and in the dual
that summand already has rank one. This example separates the bills.
The direct sum itself is easy.

## The per-round inequality

Work in one polarity and let h₀ be its rank loss. In **any** round
with current rows R group rows by common nominee x, giving groups
Gₓ. Then

    ∑ₓ max(0, |Gₓ| − d) ≤ d h₀.                              (1)

In particular a separate charge of h₀ for each distinct nominee
would miss the point. We never need the prefix property on the
quotient after contracting previous rounds' nominees.

**Proof.** Order the groups by increasing price of their nominees,
only in the analysis. For the current x let P be the original strict
prefix before x, A the union of earlier groups, G = Gₓ, s = |G|.
Use original ground sets

    X = P ∪ {x} ∪ A,      Y = X ∪ G.

These intervals form a chain, each Y contained in the next X.

First work in the current contraction of M. Every label before x
still present in that contraction is spanned by A. Indeed its
fundamental support on R can touch only rows nominating earlier
labels. This includes previously settled labels kept for structural
purposes, by the flat argument in PREFIX_ROWS. Likewise x is
spanned by A ∪ G and needs every member of G over A. Its support
meets no later group. Thus over the prefix and A, G is independent
before x and becomes a circuit after x.

The [prefix rank identity](PREFIX_ROWS.md#why-old-prices-still-apply)
transfers exactly this statement to the original M. Apply the identity
at the two cuts to A and to A enlarged by arbitrary subsets of G,
subtracting the value on A. In particular

    r_M(Y) − r_M(X) = s − 1.

Each member of G is redundant over X and the others. This persists
in Q, so (Q/X) restricted to G has no coloops. Its circuits have size
at most d, since it is a minor of the row matroid in Q/(P+x).
Contraction preserves this bound by the circuit description of
contraction. For a basis of this minor the fundamental circuits of
the nonbasis elements cover G, including the loops. Otherwise an
uncovered basis member would be a coloop. Consequently

    s ≤ d (s − (r_Q(Y) − r_Q(X))).

Put Δ(S) = r_M(S) − r_Q(S). This function is nondecreasing by the
quotient property. Substitution gives

    max(0,s−d) ≤ d (Δ(Y) − Δ(X)).

Sum along the chain, from defect at least zero to at most h₀.
This proves (1).

## Stopping without knowing h

Let u be the number of unsettled labels and w the combined number
settled in the round. The two current ranks sum to u. Applying (1)
on both sides gives

    u ≤ d w + d h.

Continue whenever 2 d w ≥ u. These rounds together scan at most
2 d n labels. At the first slow round u < 2 d h, and we have spent
at most one additional scan of n labels. Contract all known winners,
delete all known losers and run the [general solver](../general/FLOOD.md) on
the remainder. This proves the stated bound. The stopping rule is
safe on every input, including when the only available quotient is
the zero matroid.

## One algorithm for all widths

In fact use the stopping rule with threshold D, the smallest power
of two at least L. At **any** point with u remaining, the entire
subsequent cost is expected O(Du) by charging successful rounds
to the labels settled and using the terminal solver just once.
For any d ≤ D consider the first round slow for d, whether or not
we stop there. All earlier scans cost O(d n) in expectation and
the remaining bill is O(D d h). For d > D even the initial O(Dn)
bound suffices. Thus one algorithm achieves all bounds at once.

There is a finer sufficient condition. Let h(j) be the least combined
rank loss over the two quotients for width j. The same algorithm costs

    O(n + ∑_{j = 1,2,4,...,D} j² h(j)).

For each continued round charge its scan evenly to the labels it
settles, at rate u/w. The labels charged above 2j are all among
the fewer than 2j h(j) remaining at the first such round. Rates in
(2j,4j] therefore cost at most 8 j² h(j) together. The rate never
exceeds 2D on continued rounds. The last scan and terminal solve
cost O(D² h(D)) if the stopping test fires. In particular
h(j) = O(n / j^(2+ε)) for any fixed ε > 0 suffices for linear cost.
All these are bounds on structural scan sizes before applying the
conditional expected cost of each batch.

## What Lean checks

[RoundDefect.lean](../../LinearMatroid/RoundDefect.lean) checks the
one-rank group lower bound, redundancy transfer, the positive-part
telescoping inequality on a chain given the two group rank bounds,
the stopping calculation, and the count given a covering list of
short fundamental circuits. The chain construction from nominations,
existence of the cover, and composition with the comparison
algorithms are written proofs. The prefix rank identity is covered
separately in [PrefixRows.lean](../../LinearMatroid/PrefixRows.lean).
