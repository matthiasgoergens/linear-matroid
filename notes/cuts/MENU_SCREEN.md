# Finding a cheap hierarchy among many unrelated blocks

The exact block algorithm can use a different reference basis at every
node. How can we choose the nodes themselves without paying to solve
each possible block?

**Example of the bound.** On n labels list up to

    n · exp(O(m^a))

candidate blocks of each size m, with their reference bases.
Suppose somewhere in this menu there is a balanced binary partition
tree down to singleton leaves whose blocks have [cut load](CUT_LOAD.md)
O(m^b) on the actual order, with

    0 ≤ a < 1/3,       0 ≤ b < 1 − 2a.

Then exact optimisation takes expected **O(n) comparisons**.
The good tree and the identities of its good references may depend
on the entire unknown order. The algorithm is always correct and
does not need the load promise to run. There is no restriction on
the matroids inside the blocks. The unweighted searches may be
exponential.

For instance include all intervals of a public layout, giving each
interval of length m any polynomial in m number of proposed bases.
Any fixed sublinear power bound on loads in one balanced interval
tree suffices. We can even include every modification of a proposed
basis by at most m^0.2 swaps among a public neighbourhood of polynomial
size in m. The logarithm of this multiplicity is O(m^0.2 log(2m)),
so loads O(√m) still suffice, taking a strictly between 0.2 and 0.25.

The [earlier menu algorithm](../batches/CAPPED_BATCH.md#a-sufficient-condition-for-arbitrary-matroids)
pays the squared caps for all requests inside a logarithm. Here we
sample the ground set itself **before** calling that algorithm. The
screen can underestimate a few loads. Only the selected tree is
solved in full, with fresh coins. We bound the expected *total cost*
of every dangerous underestimate, so even the selection of the
tree can depend on all screening answers.

## A general selection bound

All labels have one strict price order. A menu entry i gives a nonempty
block Uᵢ of size mᵢ and two ordinary basis correction requests from
[flexible blocks](FLEXIBLE_BLOCK.md), one in each polarity. In the
simplest version choose any basis Bᵢ and its dual complement. More
generally require the two internal reference sizes to sum to at least
mᵢ. Let sᵢ be the sum of the two actual numbers of misses. Each
individual miss count is at most mᵢ.

Assign integer charges hᵢ ≥ 1 before the screen such that

    Σᵢ (mᵢ+1)² · 2^(−hᵢ) ≤ n.                                (1)

Use jᵢ = ceil(log₂ hᵢ), Dᵢ = 2^jᵢ (jᵢ+1)² and
w(m) = (1 + ceil(log₂ log₂(2+m)))³. There is a single algorithm with
expected comparison count on each order at most

    O(n + min_T Σ_{i in T} w(mᵢ) Dᵢ² (sᵢ + hᵢ)),             (2)

where T ranges over all binary partition trees with singleton leaves
using the menu. No balance assumption is needed for (2). If desired
add a fallback tree on the public labels before assigning charges.
A menu built by prior comparisons is allowed. Condition on its realised
value and add its preparation bill.

## Screen every request in linear total cost

Group by j and put p = 1/D for a group. Include each of the n keys
independently with probability p. Share this sample throughout the
group. For each request contract all unsampled reference members
and delete all unsampled nonmembers. Use [capped batch correction](../batches/CAPPED_BATCH.md)
on the sampled keys with cap mᵢ, separately for each polarity. This
returns the exact sampled miss count z, since freezing a reference bit
cannot increase misses. We keep only the count.

For a group with N sampled keys and Q = Σ (1+mᵢ)², conditional
expected cost is O(N log₂(2+Q/N)), with zero for N = 0. By (1),
Q ≤ n · 2^(2^j). Jensen gives cost

    O(np log₂(2 + 2^(2^j)/p)) = O(n/(j+1)²).

Sum over all nonempty groups. The bound has no term linear in the
number of requests. Their structural descriptions and the computation
after comparisons are free.

## A price that survives choosing the tree

If a request has true miss count k, its sampled count satisfies

    z ≤ k,       E 2^(−z) ≤ (1 − p²/2)^k.                    (3)

For clarity, the lower-tail estimate from [shared sampling](../sampling/SHARED_SAMPLE.md)
uses two independent sets of coins *within* a request. Contract
absent reference rows first. Each sampled row that lost originally
still loses, forcing at least as many outsider winners. Mark that
many before looking at the outsider coins. Each retained mark
survives deleting other outsiders. Thus z dominates a binomial
with k trials and success probability p². This does not imply
E z ≤ p k. One cheap direction with many interchangeable labels
can survive almost every sample. For example take r binary unit rows
and r cheaper copies of their sum as outsiders. The full test loses
one row. A half sample loses one exactly when it includes at least
one row and at least one outsider, with probability (1−2^(−r))².
Already at r = 2 this exceeds 1/2.

Use the estimate

    q = 2D² (hᵢ + z).

For each fixed request, Pr[k > q] ≤ 2^(−hᵢ). Indeed for the largest
nonnegative t with 2D²(hᵢ+t) < k, the event implies z ≤ t. If there
is no such t it is empty. By (3),

    Pr[z ≤ t] ≤ 2^t (1 − p²/2)^k ≤ 2^(−hᵢ),

since (1 − p²/2)^(2D²) ≤ 1/2. Notice that we need no union bound
over t. Compute q separately on each shore and add to obtain qᵢ.

Choose a tree minimising Σ w(mᵢ) qᵢ. Solve this tree **exactly**
by the flexible block algorithm, including fresh joint computations
of the actual external lists. Its conditional expected comparison
cost is O(n + Σ_selected w(mᵢ) sᵢ). For every outcome,

    Σ_selected w(mᵢ) sᵢ
      ≤ Σ_selected w(mᵢ) qᵢ + Σ_all w(mᵢ) (sᵢ−qᵢ)₊.

The first term is bounded by evaluating the estimated objective on
any benchmark tree and using z ≤ k. The second has expectation at
most Σ 2 mᵢ w(mᵢ) 2^(−hᵢ) = O(n) by (1). This proves (2).
No independence across requests, tree nodes or error events is used.

**Sharper benchmark.** Let τᵢ be the sum of the two minimum cover
sizes of improving exchanges in the two cross-only requests. We may
replace sᵢ in (2) by min(sᵢ, τᵢ/Dᵢ). Indeed the sampled fundamental
exchange graph at the reference is induced on sampled vertices, by
the definition of a minor. Its improving edges are covered by the
sampled part of any fixed cover. Its misses are bounded by its
[improving matching number](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching).
Take expectations on the fixed benchmark only. If the number of
improving edges summed across the two requests is eᵢ, we can also
use eᵢ/Dᵢ², by counting surviving edges.

## Consequences and limits

For the example choose h(m) = O(log₂(2+m) + m^a) large enough
that the charge in (1) at each size is at most n/(2m²). Thus for
every c > a, D(m) = O(m^c). The per-node bill on the benchmark
is O(m^γ) for some γ < 1 since max(2a+b,3a) < 1. A balanced tree
here means a fixed upper bound below one on the ratio of either
child size to parent size. Charge a node equally to its labels.
Along any path the charges m^(γ−1) sum geometrically. Under the
sharper benchmark, τᵢ = O(m^b) needs only a+b < 1 and 3a < 1.

There is also an unconditional way to generate candidate blocks.
Give **any** public graph of bounded degree on the labels. Include
all nonempty sets of size m inducing connected subgraphs, with at
most m^a boundary edges, for fixed 0 < a < 1/3. For each set give
one proposed basis by any unweighted rule. The number is at most
n exp(O(m^a log(2m))). Choose a starting vertex and explore its
component in public order, recording the positions of the queries
that encounter a boundary edge. There are O(m) queries and at most
m^a such positions. Replay by crossing every unmarked edge. Hence
the same linear bound applies to a hidden balanced tree of these
sets with loads O(m^b) when 2a+b < 1, increasing a slightly for
the logarithm. The graph need not represent the matroid.

We have no universal construction guaranteeing a cheap benchmark.
For example uniform matroids can defeat [every tree at one fixed
reference](CUT_LOAD.md#even-the-best-tree-can-be-expensive). This
result allows the references to vary but charges for the number of
choices. It improves the cost of discovering a hierarchy under a
structural promise.

## Verification

[MenuScreen.lean](../../LinearMatroid/MenuScreen.lean) proves the
finite rational lower-tail bound from the rank axioms using
[SharedSample.lean](../../LinearMatroid/SharedSample.lean). Theorem
`screen` allows any integer multiplier M with M p² ≥ 2 and shows
Pr[z ≤ t] ≤ 2^(−h) for k ≥ M(h+t). The calculations use separate
insider and outsider masks, which have exactly the per-request law
of one common sample. Joint batch complexity, selection and the
asymptotic bounds are written arguments.

[The finite check](../../scripts/check_menu_screen.py) enumerates all
half-sample masks on 64 five-label binary instances and one Vámos
instance. For each block it tests two references, checks (3) and
the cover and edge expectations with integer arithmetic, chooses
a minimum estimated cost tree by dynamic programming, and runs
the two certificate passes bottom up. These 2,304 checks use a
single sampling rate and direct greedy scans in place of batching.

[The pivot barrier](MENU_BARRIER.md) shows why even a menu of varying
references prepared with global quantiles need not have a cheap tree.
