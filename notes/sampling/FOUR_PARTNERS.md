# Four exchange partners for disagreements between stable filters

[Arbitrarily many partners](MANY_PARTNERS.md). Contraction lets us
match almost all disagreements between stable filters even after
deleting any linear number of edges. No rank deficit assumption is needed.

Suppose two price orders on the same matroid each have a good rule
for predicting the greedy basis of a random half. How different can
the rules be? The differences must pair up by inversions, and there
must be enough distinct edges to do so **four times without reuse**,
up to a loss for prediction error and rank shortfall.

This concerns two hypothetical orders. Neither sample needs solving
to apply the bound. Finding a useful comparison strategy from this
constraint remains open.

## Statement

Minimise in strict orders P and Q on a matroid of rank k. For each
order i choose any fixed set Zᵢ. On a fair independent mask S let
Kᵢ(S) contain the labels raising rank over their cheaper sampled
predecessors. Put

    eᵢ = E |Kᵢ(S) △ Zᵢ|,       d = k − E r(S),
    X = Zₚ − Zᵩ,   Y = Zᵩ − Zₚ,   W = Zₚ ∩ Zᵩ.

Use lower-case x,y,w for cardinalities. Draw a bipartite graph H
on X,Y. Include uv if u precedes v in P, v precedes u in Q, and
on **some restriction to a subset of X ∪ Y ∪ W** containing both,
u wins and v loses in P and replacing u by v in the P basis is
feasible. Require also that v wins and u loses in Q there. Different
edges may use different restrictions.

**Theorem.** H contains four edge-disjoint matchings of total size at least

    4 L,     L = x+y+w − 2k − eₚ − eᵩ.                       (1)

They can be balanced to within one edge. In particular each has size
at least floor(L). Since | |Zᵢ| − 2(k−d) | ≤ eᵢ by the own-coin
identity, L ≥ max(x,y) − 2d − eₚ − eᵩ − max(eₚ,eᵩ).
A negative lower bound gives no information.

The matchings need not certify simultaneous basis exchanges. Even the
endpoints refer to predictions on random restrictions, and can differ
from the global winners.

## A cut with its own sampling law

Fix A ⊆ X, B ⊆ Y of sizes a,b. We will prove

    |H[A,B]| ≥ 4(a+b+w − 2k − eₚ − eᵩ),                      (2)

where the left counts edges. Take a maximum matching of this rectangle.
Give each matched pair opposite bits, choosing independently per pair.
All remaining labels of X ∪ Y ∪ W get independent fair bits. Let T
consist of the ones. Each Zᵢ sees fair product coins because no pair
has both endpoints in it.

Write G and J for the two greedy bases on T. The expected number of
marks missed in each scan satisfies

    E |(T ∩ Zᵢ) − Fᵢ(T)| ≤ eᵢ/2.                             (3)

Indeed extend the bits on Zᵢ by fresh independent coins elsewhere
to get S. Apply [the missed-mark inequality](PAIR_TRANSPORT.md#two-deterministic-inequalities)
with source S and target T. There are no changed bits inside Zᵢ.
The two remaining terms count marked failures with their coin on
and unmarked passes with their coin off. Each test ignores its own
coin, giving (3). The two extensions can be different.

Pair G to J, fixing common winners, using the
[feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
on their differences. Count pairs from A to B. Count one point
for a first endpoint in A, one for a second endpoint in B, and
one for a fixed common winner in W. Only an A to B pair gets two.
The total points are at least the sampled count in A ∪ B ∪ W
minus both scans' missed marks. There are at most k pairs.
Consequently the expected number of A to B pairs is at least

    (a+b+w − eₚ − eᵩ)/2 − k.                                 (4)

## Why each edge buys at most an eighth on average

Take a minimum vertex cover of the rectangle. By König's theorem
it has the same size as the chosen maximum matching. Each cover
vertex therefore has a matched neighbour outside the cover. Assign
every edge to a covering endpoint, breaking ties arbitrarily.

An owner of t edges owns its matched edge, which can never have
both endpoints sampled. Conditional on the owner being sampled,
the other t−1 neighbours have independent fair bits. The probability
that this owner has any fully sampled edge of its own is

    (1 − 2^(1−t))/2 ≤ t/8.

Check t = 1,2,3 directly and use 1/2 for t ≥ 4. The two- and
three-leaf stars attain equality. Every matching on the sampled
rectangle uses each owner at most once. Summing over owners and
combining with (4) proves (2). No independence across owners is
needed. Simply taking independent coins on all labels and counting
sampled edges would give a quarter per edge.

## Combining cuts

Give source-to-X and Y-to-sink arcs capacity four and H edges
capacity one directed towards Y. A cut keeping A and Y − B on
the source side has capacity

    4(x−a) + |H[A,B]| + 4(y−b) ≥ 4L.

The different cuts need no common sampling law. Integral max flow
gives a subgraph of maximum degree four with at least 4L edges.
Pad its sides to equal size and fill degree deficits with dummy
edges, allowing parallel edges. Repeatedly remove perfect matchings
by Hall's theorem and discard dummy edges. If two colours differ
by at least two, swap them on an alternating path favouring the
larger colour. This decreases the sum of squared sizes until balanced.

## What a hard prior would have to hide

At the limiting [paid endpoint](MASK_BOUNDARY.md#implications-for-the-arbitrary-matroid-problem)
use fair-mask majority rules. Moving the rate p up to 1/2 costs
o(n) in expected filter distance by monotonicity under nested masks
and E|K(S)| = E r(S)/p. Thus d and mean eᵢ are o(n). After any
linear comparison experiment, draw two independent orders from the
posterior. Each label with posterior mark probability q contributes
q(1−q) to E[x | transcript]. Summed posterior deviations from 1/2
are o(n) in expectation, so E x = n/4 − o(n).

Hence even after the experiment the expected maximum number of edges
packable at degree four in H must be at least n − o(n). More locally,
any cut chosen **after seeing both orders** must obey (2). For example,
if deleting s vertices leaves m edges, then L ≤ s + m/4. This lets
a proposed preparation pay for dense regions by vertices and sparse
regions by edges. To exclude this endpoint it suffices to get
E[s + m/4] ≤ (1/4 − δ)n for fixed δ > 0. This is a diagnostic for
a preparation, not an instruction to compare the hidden pairs.
It would still leave the other critical densities to handle.

## Checks

[Lean](../../LinearMatroid/FourPartners.lean) proves the row count, the
star bound, aggregation given uniform local pattern counts and the
cut arithmetic. [Transport](../../LinearMatroid/PairTransport.lean) proves
the deterministic missed-mark inequality. The coupling, graph
construction, flow and posterior arguments above are written proofs.
Run `python3 -B scripts/check_four_partners.py` to enumerate every graph up
to three vertices per side and all maximum matching, minimum cover
and ownership choices.
