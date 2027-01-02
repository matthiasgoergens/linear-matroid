# How many random bits buy the one-batch speedup?

[Cyclic colours](../packets/WINDOW_SEEDS.md) give a logarithmic seed support threshold for noisy tree shuffles.

In the [clone prediction problem](CLONE_BATCH.md), allow a menu of
at most t possible comparison batches. The choice may use any
distribution, and the decoder may use unlimited random bits. On each
input the expected number of missed winners must be at most n/96.

**The sharp worst-case comparison cost is**

    Θ(n + p² + np/t).

Here p is the number of given groups of interchangeable elements.
For p of order √n the linear bound needs and suffices with
½ log₂ n + O(1) fair bits to choose the batch. The same seed works
across all groups. No internal sorting or second round is required.

There is a more general upper bound, applicable after adaptive
preparation on arbitrary matroids. It predicts using **any** extension
of the batch answers, even the worst possible one. Its hypothesis
concerns just the actual unknown order.

## Paying for the menu

The terms n and p² follow from [random batch lower bounds](CLONE_BATCH.md#why-the-random-bound-is-sharp).
Let q be the mean batch size. Discard batches larger than 2q, leaving
mass at least half. Condition on those remaining. Every input now has
expected misses ≤ n/48. Take the union of their queries and simulate
the conditional decoder. This fixed graph has at most 2tq edges.
The [fixed graph lower bound](CLONE_BATCH.md#why-a-fixed-graph-pays-b-times-as-much-per-potential-pair)
still gives Ω(np) since doubling the error keeps rb−2n/48 linear
even with padding. This proves the third term.

## A comparison theorem without clones

Take a public partition into p pieces, each of size at most B. Use
any true strict order P and constant 0 < δ < 1/4. A request is an
inequality true in P. Fix a graph of requests. In each piece allow
a hidden partition of the sources into classes, and a separate one
of the targets. Require just this property.

* Whenever a request goes from class A to class D, **all** of A
  precedes **all** of D in P.

Let c count the classes across both sides. The graph and classes
may depend on P, fixed before the seed. We give a public menu with
cost O_δ(pB + p² + p²B/t) per batch. After a uniform draw, for **every**
order Q respecting the answers one can cover the reversed requests by

    2⌈δB⌉ c + Z     labels,     E Z ≤ δ B c.

The cover may depend on Q. Z does not. No requests or class labels
are given to the algorithm. One can additionally discard e exceptional
vertices up front, adding e to the bound.

For greedy optimisation take the requests to be feasible exchanges
at the true optimum. The [inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
bounds misses of greedy(Q) by this cover. One sufficient condition
is [hidden prices](../ideals/GROUP_PRICES.md) with several distinct prices per
piece. Group each side within a piece by identical price. A winner
is before its price, a loser after its price, and prices are
nondecreasing along the remaining exchanges. The comparison theorem
even allows the classes to be concealed by an interleaving.

For clones split the original p groups into at most 2p pieces of size
at most B = ⌈n/p⌉, then use one class per side per piece. Permuting
winners with winners and losers with losers proves the required
property. Thus c ≤ 4p. Take δ = 1/4096. For B ≥ 4096 the bound is
at most 5δBc ≤ 40δn < n/96 in expectation. For smaller B simply
compare all pairs, since n² ≤ 4096²p².

## A shared seed

Put h = ⌈δB⌉, L = C⌈B/t⌉ for a sufficiently large integer C depending
only on δ, and f = ⌊δL/4⌋ ≥ 1. For every piece prepare t rows of L
slots filled with names from the piece, repetitions allowed. Require
that every h-set occupies at least 2f slots in all but δt rows.

Such tables exist separately in each piece. Draw all entries
independently and uniformly. For a fixed h-set the expected number
of hits per row is at least δL, so the chance of fewer than 2f is
at most exp(−δL/8) by the binomial lower tail. A union bound over
sets and subsets of bad rows gives failure probability at most

    2^(B+t) exp(−δ²Lt/8) < 1,

since Lt ≥ C max(B,t). Tables can be found by free enumeration.
Choose one common row index uniformly. Its slots are the anchors.

Use a fixed bipartite graph between each piece and its own L slots
hitting every h by f rectangle. Use another between each ordered
pair of slot lists hitting every f by f rectangle, including a list
paired with itself. Compare the corresponding labels, treating equality
of names as public. Costs are O_δ(B+L) and O_δ(L) respectively per
graph by sampling uniform edges and union bounding over all subsets
as in [the fixed batch](CLONE_BATCH.md#one-fixed-batch). This gives
the stated bound. Repeated names are separate slots for counting.

## Why choosing the extension afterwards is safe

Treat each source class as follows. Set aside its last h members in
P (or all if smaller). If the tail has size h and fewer than 2f slots
in this row, discard the class at cost ≤ B in Z. Each fixed tail
fails with probability at most δ. For surviving classes set aside
also the last h remaining members in Q, or all if smaller. For target
classes use the **first** members in each order instead. This accounts
for the claimed budget by linearity of expectation.

Suppose x → y survives. At least f slots of x's P-tail must be
strictly after x in Q. Otherwise at least f slots lie at or before x.
The h members set aside in Q after x all precede these tail slots in
P, so their rectangle with these slots contradicts an actual comparison.
Likewise at least f slots of the target P-tail lie before y in Q.
The slot-to-slot graph compares some two of these witnesses. They are
ordered from source to target in P, hence also in Q. This forces
x before y in Q. All uses of strict order across slots concern
distinct names, even if the tables repeat entries.

The numerical budget and two comparison contradictions are checked
in [Lean](../../LinearMatroid/BatchSeeds.lean). Table existence, counting
and the complexity bounds are written proofs.
