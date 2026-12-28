# Passing the sibling-order obstruction with chronological reports

The [sibling-order lower bound](SIBLING_ORDER.md) allows any true
weight directions. Nevertheless its very same example admits a
linear-bit prediction argument for the [sequential experiment](PRICE_CONTACTS.md).
The decoder uses the previous reports as they arrive. It never
names a partner, a sibling order or a list covering the matching.

In fact we can count **all later endpoints** with a nonnested
mutual neighbour, even when many use the same earlier neighbour.

## Statement

Take any prior, any public preliminary transcript P, and the
sequential experiment with m ≥ 8. Give a bipartite graph by grouping
winners and losers separately and specifying e links between groups.
A link means every winner in the first group is cheaper than every
loser in the second. It need not consist of matroid exchanges.
The grouping and links may be chosen in hindsight. Let C be their
expected prefix description length given P and the optimum G.

Use closed intervals of integer ranks for the light reports. A pair
is mutual if both ranks belong to both intervals. A later interval
is nested if it is strictly inside the earlier one at both ends
and has fewer than 1/K as many ranks, for an integer K ≥ 1.
Let H count labels with at least one earlier linked mutual neighbour
for which nesting fails. Both endpoints must have light reports.

With g = ceil(log₂(K+3)) we have

    m E H ≤ (12+g)n + C + 2 E e.                              (1)

In particular for fixed K, linear expected link count and linear
description, E H = O(n/m). One can take K exponential in a small
multiple of m if a small constant fraction of exceptions suffices.

The statement also works for groups that overlap. In that case
mark one group occurrence per target, and charge separately for
occurrences on the source side, as detailed below.

## Orient by processing time

Use two independent copies of the code interleaved in the actual
processing order. For an earlier winner and later loser keep the
given ranks. For an earlier loser and later winner replace rank t
by n+1−t, reflect intervals, and transpose the group graph. In each
copy sources are cheaper than targets. Nothing reverses time.

In one copy let pᵢ be the maximum rank in source group i and qⱼ
the minimum in target group j. Ignore empty groups. Thus on a link
i → j and for any source a and target b there,

    rank(a) ≤ pᵢ ≤ qⱼ ≤ rank(b).

The numbers p and q are hidden even from the decoder. On a mutual
pair both prices are in the later report [l,u]. In particular all
marked targets in group j have intervals containing the same qⱼ.

## What the earlier report supplies

On each light source report put a grid in its interval. Include
both endpoints and the first rank of each nonempty piece of the
partition into K consecutive pieces as equal as possible. There
are at most K+2 points. Every run missing the grid has length
strictly less than the interval size divided by K.

For a nonnested mutual pair the later report contains some old
grid point z. Indeed if it contains neither endpoint it is strictly
inside, and the size test gives a grid hit. Classify each source's
grid into points below pᵢ and points at least pᵢ. One count in g
bits suffices, since they are sorted. This is sent once per source
report, regardless of its number of later uses.

Mark the target as low or high according to one witnessing point.
If low, take the **largest** low point from any earlier linked
source. It is at least the witness, and at most qⱼ ≤ u. This already
predicts a rank in the target report.

## Why a rejected minimum pays only once

For high targets keep separate state per target group j.

* Initially all its incoming links are live and the record lower
  endpoint B is zero.
* If l ≤ B, send a reuse bit. Predict B, which is at most qⱼ.
* Otherwise send a fresh bit. Consider the high points of earlier
  sources on live links in increasing order. If the minimum is
  below l, discard its **whole link into j**, including future
  arrivals there. Repeat until a minimum is at least l. Send the
  number of discards in unary with a terminator. Predict this
  minimum and set B to the decoded report's lower endpoint.

Why can we discard a whole link? The rejected point z' satisfies

    pᵢ ≤ z' < l.

All future fresh lower endpoints will exceed this l. A witnessing
mutual partner then cannot be from i, since its rank is at most pᵢ.
A reuse step needs no partner information. The same reasoning shows
the current witness's link survives every discard, past and present.
So the search terminates at a point between l and the witness z ≤ u.

The decoder knows the available points and their links, with
deterministic tie breaks. It learns l only **after** predicting a
rank in the report. The current possible report intervals are
disjoint. This is why the record update is causal. Within a target
group the total cost is at most two bits per high request plus its
initial number of incoming links. Degrees, group sizes and patterns
of new arrivals are unrestricted.

## Accounting

Send G and anchor ranks as in [online merging](ONLINE_MERGE.md)
for at most 7n bits. Send the group description and two bits per
label for unmarked, low or high. Send at most gn grid classification
bits and 2n+2e bits for the high requests in the two orientations.
This gives (1) with a spare n bits. At unmarked steps use the
public conditional law. At marked steps put mass one on the
predicted report. The [subprobability argument](PROXY_BUDGET.md#paying-only-for-the-sample-order)
saves at least m bits per marked step.

With s total group occurrences, use two mark bits per occurrence,
marking at most one occurrence at any target label. Classify a
grid once per light source occurrence. Thus the right side can
be replaced by 9n + (2+g) E s + C + 2 E e. Equivalently a graph
given by paths of length three through two intermediate layers
can be charged by its number of wires. The outer wires specify
occurrences, the middle ones links. Only the paths used as
directions must be valid, so remove unused middle links first
and require every surviving path to point forward.

## On the lower-bound family

Use one source group per winner node and one target group per
loser leaf. Connect each leaf to its h ancestor nodes, including
itself. With L leaves this costs e = hL = n/2, and the graph and
groups are fixed. The bound holds for **any prior** respecting
these directions, with arbitrary interleaving of labels in weight
order subject to the directions. No preorder promise is needed.

Thus even though an arbitrary matching can require superlinear
list resources, the expected number of later labels involved in
any nonnested mutual pair is O(n/m) for fixed K. Deleting these
labels makes **every** remaining mutual edge nest in chronological
order. This does not rule out long chains of nested reports.
It also does not supply a linear-size grouped graph for arbitrary
matroids.

[GroupForecast.lean](../../LinearMatroid/GroupForecast.lean) checks the
minimum scan, preservation under whole-link deletion, and a replay
word of length at most twice the request count plus initial degree
for every high stream. It also checks the low maximum and price
inequalities. The grid, entropy and matroid applications are written
arguments.

[Deterministic preparation](FORECAST_CHAIN.md) converts the same
decoder into a worst-case comparison guarantee, including the
pass from mutual contacts to uncertified edges.

[Wire gaps](../certificates/WIRE_GAP.md) bypass nesting altogether when the network
computes the required representation coefficients, for example via
unique paths over the binary field. The argument handles arbitrary
fixed depth and gives a noisy partial answer on the current minor.

[Saving a rejected rank](WIRE_FORECAST.md) extends the grouped
argument to arbitrary depth, with a logarithmic cost in path
length per wire.
