# A small menu of layouts is insufficient, even for graphs

The [fixed-layout obstruction](IDEAL_PAIRS.md) switches the input
order after seeing the layout. Here a **single distribution** works
against every fixed layout, even against choosing the best of
exponentially many after seeing all prices.

There are graphic matroids on n edges and a law on strict orders
with the following property. For absolute constants c,δ > 0 and
**each** subcubic leaf layout, except with probability exp(−δn),
some cut separates cn disjoint pairs. Each pair is consecutive in
the true order and is an exchange at the true optimum.

Consequences on this event, simultaneously for every truthful
comparison transcript:

* The paired width of the ideal extension on this layout is at least
  cn. The conclusion holds even after learning the answer.
* On the witnessing cut, directional comparison width b and local
  ideal defect k satisfy (2b+1)k + 2b ≥ cn.
* Both conclusions still apply with cn replaced by cn−t after
  contracting and deleting any t correctly settled winners and
  losers respectively, keeping the layout with absent positions
  empty. The prices and comparisons on the remaining labels may be
  known completely.

Indeed the [two lower bounds](IDEAL_PAIRS.md#a-limit-on-preparing-a-fixed-layout)
only need disjoint crossing exchanges. Each settled label hits at
most one pair. The residual optimum is the surviving part of the
original basis. Its exchanges among surviving labels are unchanged
by the basis description of the minor. Surviving consecutive labels
remain consecutive.

By a union bound, with probability at least 1−exp(−δn/2) **every**
layout in any fixed menu of size at most exp(δn/2) has this obstruction.
A randomised comparison algorithm may choose a layout after seeing
the first q answers. Fix all coins. The at most 2^q possible layouts
give just such a menu for q ≤ δn/(2 ln 2). Average back over coins.
Hence on some fixed input, even randomised preparation requires
linear information to escape with constant probability. This applies
also to algorithms of small expected cost by truncation.

## The graph

Take two classes of m vertices each, joined by d = 64 perfect
matchings. Keep parallel edges distinct. Arrange that any left and
right subsets each of size at least m/5 have an edge between them.
Indeed independent uniform matchings miss any fixed pair of such
sets with probability at most exp(−dm/25), by exposing partners
without replacement. There are at most 4^m choices.

Add a hub with one spoke to every vertex. Thus n = (d+2)m.
Choose independently at each vertex a fair bit and a uniform
unordered pair of its d nonspoke edges. Activate a vertex if its
bit is one and all its neighbours' bits are zero. The active
vertices are independent in the graph sense.

Use the following price order, breaking all unspecified ties by ID.

1. The spokes of inactive vertices.
2. The chosen two nonspoke edges of every active vertex, consecutively
   by vertex, in either internal order.
3. All remaining nonspoke edges.
4. The active spokes.

After the initial spokes are contracted, the remaining graph has one
central vertex and the active vertices. All nonloop edges go from
one active vertex to the centre. The chosen pairs are disjoint and
each supplies the first two edges of its parallel class. Greedy
selects the first and can exchange it for the second.

## Every fixed layout

Weight just the dm nonspoke leaves. There is a tree edge with
between one third and two thirds of this mass on either shore:
move towards any incident branch holding more than half the mass
until none exists, then take the largest branch at that vertex.
Call the two edge colours red and blue.

At least m/10 vertices see both colours. Otherwise on **each**
side of the bipartition, at least m/3 vertices see red by counting
edge ends. More than m/5 are pure red. The same holds for pure
blue. A pure red left set cannot meet a pure blue right set by an
edge, a contradiction.

Greedily keep mixed vertices at mutual graph distance at least
three, removing at most 1+d² candidates per choice. This leaves
at least m/(10(1+d²)) vertices. For each, the probability of
activation and a mixed chosen pair is at least

    ρ = 2^(−d−1) / binom(d,2).

The events are independent since their closed neighbourhoods are
disjoint. For l retained vertices and S successes, E 2^(−S) is
at most (1−ρ/2)^l ≤ exp(−ρl/2). Thus

    Pr[S < ρl/2] ≤ exp(−(1−ln 2)ρl/2).

This gives the claimed constants. Only the asymptotic statement
is intended.

## What measures information here?

Even if a layout T is selected with the entire input Π available,
let q be the probability that T avoids the obstruction. Under the
product of the two marginal laws this event has probability at most
exp(−δn). The two-event log-sum inequality gives, in bits,

    I(Π;T) ≥ q δn / ln 2 − 1.

For independent public randomness use the same argument conditionally.
The result concerns the information in the layout, irrespective of
how many additional comparisons are made to describe the partial order.

This is **not a superlinear optimisation lower bound**. On this very
law linear comparisons even recover the whole order if the unspecified
orders are fixed by ID. Compare every spoke to one nonspoke edge to
find the active set. Find the two cheapest incident nonspoke edges
at each active vertex by scans. These are the chosen ordered pairs.
The specified order now follows. A layout along that order with
the full chain has b ≤ 1 and k = 0. The linear information
requirement for these two parameters is therefore tight on this law.
