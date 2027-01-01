# Local votes with restricted reassignment

[Exchange lifting](REGION_EXCHANGES.md) allowed arbitrary permutations
inside groups. What if each label has a short list of eligible slots?
The issue is whether an individual winner can return home while the
set of occupied slots stays fixed. Each winner gets a separate chance.
A single assignment returning them all is unnecessary.

## Model and bound

There is one slot per label, called its home. The slots carry a direct
sum N of arbitrary row matroids. Give each label a list of slots
including its home. A set of labels is independent in M if it can be
injected into eligible slots independent in N. This is a Rado matroid.
Indeed the [independent representatives argument](REGION_EXCHANGES.md#scattered-summands-of-a-group-rank-function)
gives exactly the inequalities |I ∩ S| ≤ rank_N(Γ(S)), where Γ is
the union of lists. The right side is increasing and submodular,
so the same tight-set augmentation proof applies. The two ranks
agree since all home edges are present.

Fix the true greedy basis G, an assignment f of G to a slot basis C,
and a partition into groups. We allow **cross-group choices**.
Write h for the number of assignments crossing groups and k for the
total minority count of G in the groups. For a group of size d,
let c count its winners assigned internally. Write Γᵢ for the
neighbourhood restricted to the group's own slots. Define

    wᵢ(c) = max min(|S|, c−|S|)
            over S in group i with |S| ≤ c and |Γᵢ(S)| ≤ |S| + d−c.

This public profile can be tabulated without any comparisons. It
measures how evenly a set with little neighbourhood growth could
divide the c requests. Write W for the sum at the actual c values.

**Theorem.** Run each row on the weights of its home labels. The
total Hamming distance b of these answers from G satisfies

    b ≤ 2k + 6h + 4W.

For instance if |Γᵢ(S)| ≥ |S| + δ min(|S|,d−|S|) for all S with
0 < δ ≤ 1, then wᵢ(c) ≤ min(c,(d−c)/δ), so W ≤ (k+h)/δ.
Each group may even be split into smaller pieces for this test,
recomputing h for that partition. Refinement never increases k.
The original voting groups alone need the coverage property.

Give the rows unit weight and assume [dispersed coverage](REGION_VOTES.md#fractional-rows)
at a = L. With P as there, sampling and repair give exact expected

    O(n + P(k + h + W)) comparisons.

In particular fixed expansion and k+h = O(n/P) suffice for linear
comparisons. These are input-sensitive bounds. We may minimise the
charge over assignments of G. A purely structural upper bound on h
is the matching number of all cross-group edges. Neither f nor the
profile values have to be learned.

## Proof

Identify slots by their home labels. In a group the internal requests
and their internal images are two c-subsets of d positions. They
differ in at most twice the minority count of the *original* group
plus twice its number of outgoing assignments. More directly, the
full winner and occupied sets of sizes g and j differ in at most
2 min(g,d−g) + |g−j| positions. Summing the latter gives

    |C △ G| ≤ 2k + 2h.

Match disagreements from C to the row answers by improving exchanges
as in [the exchange test](REGION_EXCHANGES.md#an-exchange-test-for-arbitrary-matroids).
An error-increasing pair removes the home of a winner y and adds
the vacant home of a cheaper loser x. If y can take its own home
in **any** assignment of G onto C, removing it and inserting x
at home contradicts optimality. We count the remaining pairs.

First set aside any y assigned externally, at most h. If y's home
is occupied by an external request u, that looks like a second
exception. We will account for those explicitly below.

Within a group draw an arc v → u among the c internal requests
whenever v can use f(u). For y with an internally occupied home,
write u for its occupant. There is an arc y → u. If it lies in
a strongly connected component, rotate along a directed cycle
through that arc to give y its home. A self-loop needs no change.

Order components sinks first. A prefix S has no outgoing arcs, so
Γᵢ(S) touches at most |S| internal images and d−c other slots.
Hence every prefix or its complement among requests has size at most
wᵢ(c). If c exceeds wᵢ(c), consider the first component making
the prefix larger than that bound. At most wᵢ(c) requests precede
it and at most wᵢ(c) follow it. Every strictly descending home
arc has either its target before this component or its source
afterwards. Home arcs have distinct sources and distinct targets.
Thus at most 2wᵢ(c) pairs survive this test.

At most h homes are occupied by external requests, giving at most
2h cross-group exceptions in total. Each surviving pair costs two.
Adding 2(2h + 2W) to the initial distance proves the theorem.

## Two cycles with a single minority label

Even connected, regular lists can reverse nearly every vote. Take
groups A and B of size d ≥ 2 indexed cyclically from 1. Row 1 has
two loops. Every other row i has rank one on Aᵢ and Bᵢ. In addition
to home, Aᵢ can take the next A slot and Bᵢ the previous B slot.
Use increasing cost order

    A₁, B₂, A₂, B₃, …, A_{d−1}, B_d, A_d, B₁.

The first i accepted A labels are forced onto columns 2 through i+1.
Each intervening B encounters only full columns or loops. Thus G is
A₁ through A_{d−1}. The rows choose B₂ through B_d instead. Here
h = 0, k = 1 and b = 2d−2 despite full dispersion for a ≤ d.
This defeats the home votes. Shifting the assignment used to set
up the rows solves this particular order. Can a small menu of
alternative assignments handle all orders with small k?

[Lean](../../LinearMatroid/RegionSlots.lean) checks the prefix gap,
separator and descending-edge count given the endpoint capacity
bound. The graph construction, cycle rotations and reduction to
repair are written proofs. The [regression](../../scripts/check_region_slots.py)
enumerates all 195,072 feasible request and occupied-set patterns
over four-home graphs with identity edges. It checks the blocked
home bound by enumerating assignments and tests the cycle example
for 2 ≤ d ≤ 100.

[Cheapest claimants](SLOT_PRICES.md) resolve this obstruction and
certify a fraction of the rank for bounded lists.
