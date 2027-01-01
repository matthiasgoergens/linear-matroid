# Charging sorted chains only for local competitors and bridges

[Forecasting competitor losses](CHAIN_LOSERS.md) removes the bridge charge for membership certification. The characterisation below concerns preserving exchange orientations.

Suppose comparisons so far give a strict partial order P, closed under
transitivity. Minimise with public tie breaking. Fix any chain C and
let W be all its neighbours in the [possible exchange graph](SWAP_COMPONENTS.md).
Write ≤ for the reflexive closure of P.

Call x a **bridge** for C if two possible exchanges (e,a) and
(d,b), with e,d in C, satisfy

    a ≤ x ≤ b,      d ≤ e.

Allow d = e and a = b, so every neighbour counts. No chain label counts.
Let u be the number of bridges.

**Local chain theorem.** For any positive integer d we can certify
all but at most 3u/d chain memberships using at most du deterministic
comparisons. Every real comparison is between a bridge and a chain
label. Unweighted computation is free.

The [sorted chain theorem](../entropy/CHAIN_SANDWICH.md) would bill
every outsider. Here even an outsider comparable to a neighbour can
be free. In particular if W is an antichain then u = |W|.

For a family of chains covering t distinct labels with total bridge
count U, at most dU comparisons leave at most n − t + 3U/d labels
after contracting certified winners and deleting certified losers.
Use the original transcript throughout, so overlaps are harmless.
Thus exposing chains covering a constant fraction with U = O(n)
on every recursive instance suffices for linear comparisons. This
is a sufficient condition. We have no general way to expose them.

## Exactly which slots must vary?

Consider maps from legal orders to legal orders preserving the
orientations of all possible exchanges incident to C. Each bridge
must vary its slot under **every** such map. Indeed there is a
legal order with e before a and another with b before d, since the
exchange endpoints are incomparable. The respective images put x
after e and before d, respectively. Below we freeze every other
outsider simultaneously. This necessity applies to preserving the
orientations. It gives no comparison lower bound for optimisation.

The reversed order d ≤ e matters. Take two parallel pairs (d,a)
and (e,b) in direct sum, plus arbitrarily many loops f. Require
d before e and a before every f before b, with no cross relations.
Both competitors can cross either chain label in legal orders,
but their exchanges are in forward order. Only a and b count.
All loops can be frozen in the gap between d and e.

## Freezing the rest

We construct a virtual legal order preserving the orientations of
all exchange edges incident to C. This suffices by [direct exchange](DIRECT_EXCHANGE.md).
We will never have to find the whole virtual order.

For each c in C put x in the public set F(c) if either

* x precedes c in P, or
* x ≤ f ≤ b for some nonbridge f and some exchange (d,b) with d in C
  and d ≤ c.

These are downsets, nested increasingly along the chain, and c is
outside F(c). The second rule places a nonbridge before c whenever
a neighbouring successor could require it there.

The key check is that **a possible exchange partner x of c cannot
belong to F(c)**. The first rule would make the partners comparable.
In the second rule (c,x) and (d,b) would witness that f is a bridge.

Declare x virtually before c when

1. x belongs to F(c), or
2. x is really before c and every nonbridge y ≤ x belongs to F(c).

Again these sets are nested downsets, exclude c and contain its
strict predecessors. Thus they describe legal slots between chain
labels. Order the outsiders within each slot by one public linear
extension of P. Every nonbridge has exactly the public cut pattern
by taking y = x. Every exchange partner x of c stays
on its real side of c since when x really precedes c, each nonbridge
y ≤ x qualifies for F(c) with f = y, b = x and d = c. The converse is the key check above.

## Simulating the probes

The chain enlarged by **all nonbridges** is now publicly sorted in
the virtual order. To compare a bridge with an original chain label,
use the rule above with at most one real comparison. To compare it
with a nonbridge in a known slot, consult the public tie order. If
the bridge comes first in a tie, test whether its slot is at most
that slot. Otherwise test strict inequality. Each test is a single
cut at an original chain label or a constant at an endpoint.

Apply the sorted chain theorem once to this enlarged chain with u
outsiders. Keep only the certificates on C. Virtual memberships off
C may be wrong for the real order and must be discarded.

## A connected example

Take k groups, each with a chain of k−1 labels and k unordered
outsiders. Start with the direct sum of rank-k uniforms on the
groups. Add a free extension z, so z raises rank over every
nonspanning set. Require all chain labels before z and impose no
other cross-group constraints.

Each chain sees precisely its own k outsiders. Before any chain
label z is absent, so an exchange across groups is impossible.
Each local pair of a chain member and an outsider can exchange
after filling k−1 places in that group with the earlier chain
members and enough other outsiders. Yet z can exchange with any
outsider after all chains and one outsider per other group.
Thus the possible exchange graph is connected. Summing the old
outsider bills over these chains gives order k³, while the bridge
bill is k². This illustrates the accounting, without claiming that
the example itself requires the theorem.

## Lean scope

[ChainBridges.lean](../../LinearMatroid/ChainBridges.lean) proves
downward closure, nesting, diagonal exclusion, freezing, the forced slot change given the two orientations, and preservation
of the greedy decisions for any legal order realising the cuts.
Slot construction, probe simulation and combining the separate
[chain bound](../../LinearMatroid/ChainSandwich.lean) with this
reduction are written arguments.
