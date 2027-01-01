# Strict-majority tests can cost quadratic volume

[Switching direction](../repair/BINARY_MARGIN.md) controls error
at any recursion depth when each commitment has a strict majority
in the current minor. Can we always find cheap
[circuit tests](../repair/BINARY_TESTS.md) giving that guarantee?
Even on binary orders, **visiting a constant fraction of the keys
can take quadratic ordinary solver volume** under this rule.

The distinction is important. On the very same family one matching
of ordinary calls of total volume m solves the binary problem. It
is the requirement to certify every possible rejection separately
by a strong circuit in the current minor that costs so much.

## The rule

Take q labels per key. A test chooses either the current grouped
rank or its dual (with order reversed). Call the chosen rank G.
The helper is any ordinary matroid on a subset of remaining keys,
one occurrence per key. For every circuit C and every i in C require

    G(C) − G(C − i) < q/2.                                    (1)

Charge the helper's ground-set size. We may commit any subset of
its greedy rejections, deleting them in the primal direction and
contracting them in the dual direction. Only these commitments
change the minor. We allow arbitrary adaptation, including using
all earlier observations to choose the tests. Count a visit only
when committing a key. On a binary order the rule is sound since
a rejection is last in some circuit, and correct commitments
preserve the other counts. Tests in a simultaneous batch may use
the same pre-batch minor.

## A cycle of clusters

Take 2n clusters around a cycle, n ≥ 2. Each cluster has two keys.
Each edge contributes one copy of the uniform matroid of rank two
on the four keys at its endpoints. Use separate labels for each
edge. Thus q = 2, m = 4n, and the matroid is self-dual up to
the natural relabelling in each edge. Repeating each row equally
gives any even q.

Designate one winner and one loser per cluster. Put all winners
before all losers. Every row takes exactly its two winners, so
this is binary. In particular the instance admits at least
2^(2n) binary answers. Pair consecutive clusters into n blocks
numbered 1 to n. Within the winners use increasing block order,
and within the losers use decreasing block order. Break ties
within each block arbitrarily. These priorities are fixed before
the algorithm starts.

## A circuit propagates along untouched edges

On an edge with both clusters untouched the summand remains
uniform of rank two, also in the dual. If a circuit of the helper
uses one or two keys there, each such key gains a full unit from
this row alone, violating (1). Hence it uses zero, three or four.
In particular touching either cluster forces it to touch the other.
This applies independently of everything done outside the edge.

Initially any circuit must therefore meet every cluster. In fact
the initial nullity of any allowed helper is at most two, since
removing the two keys of one cluster kills all circuits. This
is sharp by taking the uniform helper of rank m−2.

Now suppose blocks j through n are untouched. Any circuit hitting
this suffix meets every cluster of the suffix, by propagation
along the path. It contains at least three keys of **each** of
its blocks, hence at least one winner and one loser in block j.
In primal order the latter loser follows every key of every
later block. In reverse order the former winner does the same.
Consequently no key of a later block can be last in that circuit
in the chosen direction.

It follows that first visits come in increasing block order,
even with arbitrary switching. A single call or simultaneous
batch can make at most one new block visit. The call first
visiting j pays at least 3(n−j+1) by the circuit witnessing its
rejection. For t distinct blocks visited, total volume is at least

    3t(2n−t+1)/2.

This holds pathwise, even with advance knowledge of the input.
Committing a constant fraction of keys visits a constant fraction
of blocks. Even an expected linear number of visits implies
quadratic expected volume since the displayed bound is ≥ 3nt/2.
Untouched blocks contain both winners and losers, so stopping
when all remaining keys have the same answer does not evade it.

## The rule can finish, and a small change avoids the cost

For a matching quadratic example choose the same cluster order
within each block for winners and its reverse for losers.
Repeatedly delete the last key, then contract the first key,
using the uniform helper on all remaining keys of corank one
in the appropriate direction. These two steps remove a whole
cluster. Before a deletion, each nonempty edge has four labels
of rank two, or two of rank one after its other cluster was
removed. Thus the full circuit passes (1) in the primal. After
deleting the loser, each incident edge has three of rank two
or one of rank one, hence dual rank one or zero respectively.
The full circuit now passes (1) in the dual. This proves
attainability on the stated order.

At the **nonstrict** cap q/2 we can simply solve the rows of a
perfect matching of cycle edges in one round. In each row the
three-element circuits have zero gain from that row and at most
one from the other. On every binary order the matching answers
are unanimous with the unqueried rows, so we can read both
winners and losers immediately. Even if only rejections may
be committed, run the same matching simultaneously in both
directions for volume 2m. With noise one matching still gives
absolute count error exactly Σ min(cᵢ,2−cᵢ), since each split
vote costs one. This illustrates the difference between using a
tie in one simultaneous forecast and letting it propagate down
an [arbitrary sequence](../repair/BINARY_MARGIN.md#at-a-tie-one-unit-can-travel-the-whole-path).

There is no lower bound here on comparisons with reuse, arbitrary
decoding, or tests combining the evidence of several calls.
[Lean](../../LinearMatroid/CircuitSuffix.lean) proves propagation
from the edge condition, the first-block implication given the
priority constraint, and the quadratic bound for charged visits.
The reduction from circuit tests to these hypotheses is written.
