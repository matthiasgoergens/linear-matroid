# Repair by the number of wrong coordinates

[Recursing on the marked keys](TENT_REPAIR.md) improves the factor
16^t below to O(log₂²(2L)) under the same hypotheses.

A single wrong count may stand for millions of wrong membership bits.
What can we do if there are only a few such counts? The
[signed tests](SIGNED_JUMPS.md) let us pass a sparse forecast down
through the samples themselves.

Let f be a known submodular function on n ≥ 1 keys. A public poset P
is respected by the hidden order. Suppose a public vector y differs
from the greedy increment vector on at most r keys **on each extension
of P**. The identities of these keys may vary. Take D ≥ 1 bounding
each marginal's number of strict decreases on an unrestricted chain
avoiding its key. Put

    H = 1 + log* n,      L = ⌈H log₂²(2HD)⌉,
    t = ⌈√(log₂ L)⌉.

**Theorem (written proof).** Exact recovery takes expected

    O(n log₂(2D) + r L 16^t)

comparisons on each input. The solver needs neither y's error signs
nor r. All noncomparison work is free. Take the minimum with the
[dense bound](SIGNED_JUMPS.md).

For bounded D the coefficient of r is H^(1+o(1)). Thus for every
fixed ε > 0, r ≤ n/H^(1+ε) gives expected linear comparisons even
for real increments of arbitrary magnitude. For ordinary matroid
membership use [count repair](../repair/ROOT_REPAIR.md) instead,
which also allows a forecast good only on the actual input.

## Why the sample inherits the full guarantee

At a problem of size u do the forward filter from
[signed jumps](SIGNED_JUMPS.md#1-test-one-key-inside-a-packet).
Assign each key in the downclosure of the sample to its earliest
sampled successor. In each packet use any public topological order
with its owner last. Break that list into consecutive pieces of size
at most b. Give each piece the key of its owner, using public tie
breaks, and predict the **sum** of y over that piece.

Pass the following poset to the recursive solver. Order pieces of
one packet by the tie breaks. Put a piece before another whenever
some member of the first precedes a member of the second in P.
Close transitively. These constraints hold in the true piece order
because the earliest sampled successor of a predecessor cannot
come later than that of its successor.

Expand **any** extension of the piece constraints. Append the omitted
keys in topological order. The result extends P since the covered
set is an ideal. The greedy increment at a piece is exactly the
sum of the original increments on that expansion. Every erroneous
piece therefore contains an erroneous key, and the pieces are disjoint.
There are at most r such pieces. This holds even when the sample
is empty or when all the errors in some packet cancel.

Use the same procedure in the reversed problem with negated prediction.
A modular shift applied to both target and forecast leaves all errors
unchanged. Each direction passes on the same bound r. The two can
use different packet assignments. Only their answers are needed
to run the two filters.

## Accelerating the descent

Use 2t pilot levels numbered i = 0,...,2t−1. At each node on level i set

    bᵢ = 2^(i+4),       pᵢ = 1/bᵢ.

Sample independently in each direction at rate pᵢ. Solve each sampled
piece problem by going down one level, then finish the corresponding
filter using the exact sample answer. Do not reject large samples.
Both filters use the node's original P. As in the signed tests, on
return use the full transcript to group frozen keys around the union
J of marked keys. This final packet solve is **terminal**, with cap L
instead of bᵢ. Use the unconditional [drop bound](DROP_MERGE.md)
there and for every pilot reaching level 2t. Skip empty problems.

The finite depth makes termination independent of whether an individual
sample shrinks. The induction for correctness uses the two signed tests,
then the frozen swap argument. A caller can replay comparisons of
pieces using their owner keys and free tie breaks. Every compatible
parent extension with the same transcript induces the same assignment
and an admissible order of pieces.

## Account

Write Nᵢ for expected total pilot size at level i. Conditional on
entry, the two child sizes together have expectation at most
4u/bᵢ, including subdivision. Hence

    Nᵢ ≤ n 2^(−i(i+3)/2),       N_{2t} ≤ n/L.

The current drop bound is at most Dᵢ = D ∏_{j<i} bⱼ by the
[packet lemma](DROP_MERGE.md#1-two-facts-about-whole-keys).
The assignments and two row tests at this node have expected cost
O(u log₂(2+Dᵢ bᵢ)), by the missing-packet estimate in signed jumps.
The logarithm is O(log₂(2D)+(i+1)²). Thus all local work sums to
O(n log₂(2D)).

For every terminal task the key count is at most n, and the drop
bound at most L D_{2t}. Its logarithm is O(log₂(2D)+t²), which
is O(log₂(2HD)) since log₂ L = O(log₂(2HD)). Thus one terminal
key costs O(L) expected comparisons.

At a node, E|J| ≤ 2r bᵢ by the own-coin argument. The final solve
has at most |J| + u/L keys. Across at most 2^i nodes the mark
charge sums over levels to

    Σ_{i<2t} 2^i · 2r · 2^(i+4) = O(r 16^t).

The subdivision terms and bottom pilots together cost O(n/L) keys.
Multiplying by the terminal price proves the theorem.

## What this changes for prediction

One may take y from any compatible order. It is enough to shrink
the **diameter** in Hamming distance of the remaining answer family,
without locating a single common fixed coordinate. The extra input
needed for a grouped proxy is a bound on marginal drops. For example,
with u proxy keys, drop bound D and diameter r, it suffices that
u log₂(2D) + r L 16^t = O(n) to solve the proxy within a linear
budget on n original labels. Here H,L,t use u. The proxy must
still predict the original optimum accurately enough for
[fresh repair](../repair/PREDICT.md). We do not have a universal
construction of such proxies.

[SparsePackets.lean](../../LinearMatroid/SparsePackets.lean) checks
the disjoint packet error inequality for integer lists and the volume
recurrence arithmetic. The [finite check](../../scripts/check_sparse_packets.py)
enumerates 1,920 four-key sample and cap cases and expands 4,118
legal piece orders. The full algorithm and expected cost are written
proofs.
