# Pay once for frequent partners throughout a recursion

[Finding the splits](../pivots/PARTNER_CODE.md) uses this budget at all
probability scales to encode the hidden order via a maximum forest.

At the root, compare every pair with [threshold probability](PIVOTAL_GRAPH.md)
at least τ. Split into an early restriction and a late contraction.
Recompute the probabilities in each child and compare every newly
frequent pair. Repeat with arbitrary splits, caching comparisons.

**Theorem.** For 0 < τ ≤ 1, this uses O(n/τ⁴) comparisons **over
the whole tree**. For any fixed τ and integer k, it also costs
O_{τ,k}(n) to compare every pair at graph distance at most k in
the current frequent-pair graph at every node. The tree may be a
path of successive single-element removals. No balance is needed.

Fix shifts p in [0,1] at the root and inherit them on every label.
The shifts need not be fractional bases in the slices. Computing
the probabilities is free in the comparison model, e.g. by piecewise
polynomial integration for rational shifts and thresholds.

This is an online allowance. A node only needs to know its own
matroid. The next split can depend on the comparisons just made.
It need not respect the real order for the accounting theorem.
The theorem does **not** pay for finding the splits or guarantee
that such arbitrary splits preserve the answer. It handles multiway
ordered splits by binary refinement.

The earlier cubic cut bound only counts edges *while they are
frequent and their endpoints are separated*. A pair can become
frequent, fade away and eventually be separated at probability
zero. Here we count the comparison even then.

## 1. A release experiment whose answers have bounded variation

Fix any realised tree. Choose a total order by reading its leaves
from left to right, breaking ties arbitrarily. This auxiliary order
is used only in the proof. It can depend on the entire finished tree.
All the randomness below is fresh.

Draw synthetic priorities Sᵢ independently uniform on
Iᵢ = [−pᵢ,1−pᵢ]. Set h = τ/16. For t in [−1,1] use the same two
masks everywhere, intersected with the local ground set,

    C = {i : Sᵢ ≤ t},        U = {i : Sᵢ ≤ t+h}.

Contract C, delete the complement of U and run greedy on U−C
in the auxiliary order. Write Xᵥᵢ for the bit that i is a free
winner at node v, zero if it is not free. For each parent v and
i there, let v(i) be its child containing i. Define

    δᵥᵢ = ∫ Pr[Xᵥᵢ ≠ Xᵥ₍ᵢ₎ᵢ] dt.

For each fixed draw and t, the [two-slice identity](RELEASE_GAP.md#the-two-slice-identity)
bounds the number of changed bits at v by dᵥ(C)+dᵥ(U), where
dᵥ(Z) is the parent rank on Z minus the two child ranks on Z.
Both rank differences telescope over the tree. Each root rank is
at most n. Integrating over a range of length two gives

    ∑ᵥ ∑ᵢ δᵥᵢ ≤ 4n.                                            (1)

The auxiliary order matters here. Every split puts its entire early
child before its late child. Independent synthetic greedy orders at
the nodes would not give this argument.

## 2. Observe a pivotal probability through a free winner

Fix i. Given that i is free, the set tested for spanning i consists
of earlier labels with S ≤ t+h and later ones with S ≤ t. Earlier
and later refer to the auxiliary order. For j ≠ i let g(t), f(t)
be the probabilities of spanning i with j forced present, absent,
respectively. Define the directed auxiliary weight

    wᵥᵢⱼ = ∫ (g(t)−f(t)) dt

over those t satisfying both

    [t,t+h] ⊆ Iᵢ,          [t−h,t+2h] ⊆ Iⱼ.

Use zero for self-pairs and absent partners. Three facts suffice.

**Row mass.** ∑ⱼ wᵥᵢⱼ ≤ 1. The unconditional span probability using
the shifted tests on the other labels increases with t. Off finitely
many breakpoints its derivative sums g−f over all j with a changing
inclusion rate, by multilinearity. The integration ranges only omit
nonnegative terms.

**Approximation.** Write q for the ordinary threshold probability
in the node, independent of the auxiliary order. Then

    qᵥᵢⱼ − 5h ≤ wᵥᵢⱼ ≤ qᵥᵢⱼ + h.                              (2)

The ordinary formula integrates the conditional difference with all
tests at t on Iᵢ ∩ Iⱼ. Trimming the integration range loses at most
4h. For each of forced presence and absence, the new span probability
is between the old probabilities at t and t+h. Its integrated
increase is at most h by monotonicity and unit range. Subtracting
these increases changes the result by at most h in either direction.

**Stability.** For each child transition along i's path,

    h² |wᵥ₍ᵢ₎ᵢⱼ − wᵥᵢⱼ| ≤ δᵥᵢ.                               (3)

On the integration range, i is free with probability h. Independently,
the bit admitting j to the span test has both outcomes with probability
at least h, whichever side of i it lies on. Couple parent and child
by the same masks. If j is outside the child, still condition on that
same bit, which the child ignores. In the two cases the conditional
disagreement probabilities dominate |g'−g| and |f'−f|, where primes
refer to the child. Multiply their sum by h² and integrate. This is
why one release experiment can monitor all the partners of i.

## 3. Charge changes to the graph

For one row transition write aⱼ,bⱼ for the old and new weights,
padding by zero. From (3) and the row mass bound,

    ∑ⱼ (bⱼ²−aⱼ²)₊ ≤ 2 ∑ⱼ bⱼ (bⱼ−aⱼ)₊ ≤ 2δᵥᵢ/h².

Thus the sum of all positive changes in squared weights is at most
8n/h². Initial squared mass is at most n. In particular, summing the
**maximum** squared weight ever seen for each directed pair costs
at most n+8n/h². Every pair we compare reaches at least 11h in
both directions by (2). This proves the first claim.

For the neighbourhood claim maintain an auxiliary undirected graph.
Insert an edge at q ≥ 16h and retain it until q ≤ 8h. Restrict to
each child when splitting. The graph contains every currently frequent
edge, and has degree at most 1/(8h) by the ordinary row sum bound.

Each insertion after a removal requires a rise from w ≤ 9h to
w ≥ 11h, costing at least 40h² of positive squared variation.
First insertions can also use the initial mass. Follow either endpoint
of each edge consistently. After separation the edge cannot reappear.
Hence there are O(n/h⁴) insertions. A deletion never creates a
shorter path. Each insertion creates at most O_k((1/(8h))^(k−1))
new pairs within distance k, by counting paths using that edge in
the graph just after insertion. Process deletions before insertions
at a node. Compare new neighbours as needed and retain the answers.

## What this buys

In any recursive algorithm on ordered slices we can now use all
constant-radius neighbourhood orders of the current frequent-partner
graph for linear total comparisons. For example we can supply each
node with the sorted neighbourhood of each vertex for free within
this allowance, using distance twice the desired radius. The
[one-round comparison result](PIVOTAL_WINDOW.md) can also use its
matching at every node. Its gains relative to empty transcripts
cannot simply be added.

A useful remaining question is how to select a productive split
using these cached comparisons. For a large uniform matroid every
pair has probability 1/(n−1), so this menu alone cannot be a universal
solver. The small independent-rounding-loss regime still matters.

[Lean](../../LinearMatroid/PivotalTree.lean) checks the conditional mixture
bound, the shifted integral arithmetic, the positive variation sum,
the path maximum argument, insertion credit and tree telescoping.
The [two-slice identity](../../LinearMatroid/ReleaseGap.lean) is formalised
separately. The continuous probability model, its coupling and the
graph algorithm above are written proofs. [Exact checks](../../scripts/check_pivotal_tree.py)
integrate the probabilities on all interval splits of the supplied
examples. The test uses that the early child's free winners only
increase and the late child's only decrease, so absolute differences
of integrated membership probabilities give δ exactly.
