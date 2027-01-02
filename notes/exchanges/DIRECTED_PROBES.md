# Removing the logarithm from sorted exchange rows

Use the [oriented row cover](ORIENTED_ROWS.md) of the possible
exchange graph. A row at a label is a sorted list of its neighbours.
Each edge need be covered at just one endpoint. All unweighted work
is free, including enumeration of all attainable greedy answers.

**Theorem.** Suppose every induced subgraph on s labels admits a
cover by at most ks rows, for an integer k ≥ 1. Then exact minimum
basis takes at most **728kn deterministic comparisons** beyond the
known order. In particular the dependence is linear in the maximum
fractional row density, rounded up to at least one, by the factor-two
rounding argument in the preceding note.

More generally, one round costing O(s+D) leaves at most 3s/4
ambiguous when there are s ambiguous labels and the current cover has
D rows. We can recompute the cover and its price every round. A
linear sum of the successive cover sizes suffices.

## A row search with a predicted direction

Suppose there are at most 2^s records, at least one true, initially
of weight one. Each signed row is a sorted list and a centre. Every
record may forecast one entry that **must precede the centre** if
the record is true, or abstain. A requirement in the other direction
uses a separate row with the entire order reversed. We aim to limit
how many forecasts of each surviving record are still ambiguous.

Fix K = 120k. Process at most 2ks signed rows. In each row repeat
with W the current total weight of records, including abstentions.

1. Find the last index j whose inclusive tail of forecasts has
   weight at least W/K. If none exists, finish the row and multiply
   the weights of all nonblank records by 16.
2. Compare entry j with the centre. If the centre is earlier, discard
   every record in the inclusive tail. They all require entry j
   before the centre. Repeat on this row with the new W.
3. Otherwise all forecasts through j are settled. Multiply the
   weights of records in the strict tail by 16 and finish the row.

No true record is discarded. We can count a comparison even when its
answer is already public. If the test fails the weight drops by at
least a 1/K fraction. When the row finishes the boosted mass was
strictly less than W/K before boosting, including the blank-test
case. Every still unresolved forecast of every surviving record
was boosted. A forecast resolved indirectly may get a boost as well.

The important difference from binary searching to precision 1/k
in each row is that only one successful probe per row is charged.
Every extra probe rules out records, and the loss is shared across
the entire computation.

## Integer accounting

After m rows and f failed probes, the invariant is

    2^f W^K ≤ 2^(sK + 30m).

Indeed at a failure, writing w for the new weight and r for the
discarded weight, we have w+r ≥ (1+1/K)w, so (w+r)^K ≥ 2w^K.
At completion with boosted mass r we have

    (W+15r)^K ≤ (1+15/K)^K W^K ≤ 2^30 W^K.

For the last inequality raise first to the power K/30. For any
positive integer j, (1+1/(2j))^j ≤ 2 by the binomial expansion
bounded termwise by the geometric series. Lean uses a telescoping
integer inequality instead.

If a surviving record has h unresolved signed forecasts, W ≥ 16^h.
Consequently

    f + 4Kh ≤ sK + 30m ≤ 180ks.

There are at most 182ks comparisons and h ≤ 3s/8. A record can be
chosen after all probes. This also proves termination since positive
weight remains and the failure budget bounds every finite prefix.

## One pass serves both directions

Use one record for every possible basis B at the start of a round.
Its order Z adds the fundamental exchange comparisons for B to the
public comparisons. The two forecasts on each row are the last
forced predecessor and the first forced successor of its centre
in Z. Use the reversed sign convention for the latter.

Fix any remaining input. The [signed row injection](ORIENTED_ROWS.md#use-each-row-in-two-directions)
charges all ambiguous winners to distinct unresolved signed forecasts
of its true record. In the reversed dual, the complementary basis
has exactly the reversed order Z, since the exchange arcs reverse.
Its signed forecasts are the very same comparisons with the two
roles interchanged. Thus the same h bounds ambiguous losers as well.
A forecast may be charged once in each direction. This leaves at most
2h ≤ 3s/4 ambiguous labels in total.

Keep the full matroid. Every remaining possible exchange touches
only ambiguous labels and was possible originally. Thus the cover
hypothesis continues to apply. Summing 182ks over geometrically
decreasing s proves the theorem. For a variable bill use the current
k = max(1,⌈D/s⌉) whenever s is positive.

## Scope

[DirectedProbe.lean](../../LinearMatroid/DirectedProbe.lean) proves
the growth and shrinkage inequalities, the invariant for a trace of
weight updates, and both numerical bounds. [OrientedRows.lean](../../LinearMatroid/OrientedRows.lean)
verifies the injection under its stated forecast and order hypotheses.
The construction of the weighted quantile search, its realisation of
the trace, dual reuse and the overall comparison algorithm are written
arguments. No total machine-time bound follows.
