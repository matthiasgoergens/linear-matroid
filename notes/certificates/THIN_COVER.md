# Sort a few endpoints and expose the remaining errors

[Ordered matchings](ORDERED_BLOCKS.md) avoid sorting on dense proposal
graphs with no large empty rectangle, even at full matching size.

Consider the hidden active bipartite graph of [sparse cover](SPARSE_COVER.md).
Let n ≥ 1 and ℓ = ⌈log₂(2n)⌉. Suppose some k vertices meet all but
w active edges. Neither the vertices nor k nor w need be known.

**Theorem.** In expected

    O(k ℓ + n log₂(2 + w/n))

comparisons, obtain a sorted set S of endpoints of a matching of
active edges and learn **every** edge direction outside S. The
bound holds for the best tradeoff between k and w on the actual
input. All answers are exact. The comparison cost is linear when
k = O(n/ℓ) and w = O(n), even if there is a perfect matching.

Now treat the exposed edges outside S as public. Run the
[sorted probes](SPARSE_COVER.md#the-probe-lemma) on edges into S.
We still have |S| ≤ 2|D| for every true cover D, by disjointness
of the matching. Thus the same cost for fixed ε protects **all**
covers, extending each by at most ε|D| extra vertices simultaneously.
If S is empty everything is already exposed. The same argument
handles any additional public edges. In particular we retain the
[rank objective](SPARSE_COVER.md#application-to-exchange-graphs).

## A greedy scan with two charges

Choose an integer Q ≥ 1. Independently keep every proposal with
probability 1/Q. Run the [matching pilot](MATCHING_PILOT.md) on
these proposals using independent coins. Sort the endpoints S of
the resulting m matches. On the original proposals disjoint from
S, learn every direction by [graph correction](../batches/BUCKET_GRAPH.md).
Write R for the number of active edges in this last step.

The key estimate is

    E[Qm + R] ≤ 2(Qk + w).                                    (1)

Freeze the original order, a witness of size k and the random
tape of the pilot, leaving only the thinning random. The pilot's
[fixed path order](MATCHING_PILOT.md#why-the-pilot-can-pay-for-pending-rows)
uses the same paths on all subgraphs. Use n to set its depth.
This detail matters. An arbitrary maximal matching chosen after
seeing the thinning need not follow this argument.

Imagine scanning the full active graph in that fixed order.
Skip edges with a used endpoint. On a free edge reveal its
thinning coin. A head takes the edge and a tail passes it over.
Every edge counted by R was a free tail. We may overcount by
charging even tails whose endpoints get matched later.

Call an edge red if it touches the witness, grey otherwise.
Charge Q on heads and one on tails. Each coin costs 2−1/Q in
conditional expectation. There are at most w grey coins. The
expected number of red coins is Q times the expected number
of red heads, hence at most Qk since every red head consumes
a fresh witness vertex. This proves (1). Equivalently put credit
2Q on each witness vertex and two on each grey edge. The expected
credit consumed at each free edge pays for the coin.

[Lean](../../LinearMatroid/ThinCover.lean) checks (1) for the
abstract decision tree with one head and Q−1 tails, counting unused
tape suffixes too. The reduction of the pilot to this tree and the
comparison bounds below are written proofs.

## Choosing the rate

The pilot plus endpoint sort costs expected O(n + ℓ E m).
Indeed on each fixed thinning the maximum matching size is at
most twice the size of any maximal matching there. Average the
pilot bound over thinnings before using (1).

Graph correction costs expected O(n log₂(2 + E R/n)) by concavity,
using fresh coins. For the linear case take Q = ℓ directly. More
generally set Q = ℓD. Substitution gives the bound

    O(n + kℓ + w/D + n log₂(2 + (ℓDk + w)/n)).

For a known witness size w in edges, D = max(1,⌈w/n⌉) suffices.
Indeed 2 + (ℓDk+w)/n ≤ (2+w/n)(1+ℓk/n), and the second logarithm
costs O(ℓk) after multiplication by n.

To avoid knowing either parameter, try budgets b = 1,2,4,8,...
with D = 2^b. Interrupt each attempt at Cbn comparisons, using
fresh coins on restart. Once b ≥ kℓ/n + log₂(2+w/n), the expected
cost of an uninterrupted attempt is O(bn) by the same display.
Choose C large enough for conditional failure probability at most
1/4 from then on. The geometric tail and earlier budgets together
cost the stated order. One can fall back to sorting at b ≥ ℓ.

## Why exposure helps

Take a graph with n/ℓ dense star centres and an arbitrary matching
on the rest, all active. An ordinary maximal matching can force us
to sort a linear number of endpoints. Graph correction alone sees
up to order n²/ℓ errors. Thinning makes the matching cheap to
expose and pays for sorting the centres that matter. No decomposition
is supplied to the algorithm.

On a complete active rectangle with both sides linear, the bound
still permits sorting. A useful next step would be to allow dense
rectangles to be exposed as units as well.
