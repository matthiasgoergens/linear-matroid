# Local repair after near-sorting

[Random pair votes](../rivals/PAIR_VOTE.md) measure the area under the
prefix-rank excess. Projection converts any weak vote into a
random feasible basis. Greedy completion can slip below half.

[Two expensive endpoints](../graphic/HIDDEN_FRAME.md) give a full expected linear
algorithm when each outsider improves on at most two insiders. This
requires the bound only at the initial basis.

Minimise in strict order. A [global drain](../heaps/DRAIN_GREEDY.md) can miss
every membership on the staircase. Here is a local repair operation
which in particular fixes that example. It makes additional comparisons.

## Let the matroid choose the comparison groups

Given **any** candidate basis B of size r, each b in B nominates the
cheapest member of its fundamental cocircuit

    D_b = {b} ∪ {x outside B : B − b + x is a basis}.

All distinct nominees W are in the true optimum. Indeed D_b is the
complement of the hyperplane spanned by B minus b. Every label cheaper
than its minimum is in that hyperplane, so the minimum raises rank in
greedy. Compute all nominations at once by the [set maxima bound](../../THEORY.md#verification-and-sampling)
in reversed order, in expected O(n) comparisons. Directly scanning
every cocircuit separately can cost quadratic comparisons.

For an outsider x define its load

    d_x = |{b in B : x can replace b and x is cheaper than b}|.

Put d = max(1, max_x d_x), using 1 for no outsiders.
Then

    |W| ≥ r/d,        r − |W| ≤ ∑_x max(0,d_x−1).

An insider can only nominate itself among insiders. An outsider can
receive at most d_x nominations. Count nominations, or sum duplicates
after the first. After contracting W the residual rank is exactly
the number of duplicate nominations. We can observe this quantity
without computing the loads. One may also run the reversed dual
operation to certify losers.

**If each outsider improves on at most one exchangeable insider, one
round recovers the exact optimum.** No bound on the number of outsiders
improving on a single insider is necessary. Large d is only a warning,
since a cheaper competitor can prevent a potential collision.
On the balanced uniform matroid with B the expensive half all r labels
nominate the same outsider, so the warning can be real.

## A local guarantee for soft drains

Take B by greedy in flattened first-report order. Every b exchangeable
for x precedes x in that order. Indeed the greedy basis accumulated
before rejecting x spans it, so the other members of its fundamental
circuit are already present.

There is a simultaneous bound across all exchanges. At each true
threshold let P be the i cheapest labels. Every b outside P with an
exchangeable x in P lies in R_i minus P, where R_i is the first i
batches' union. This follows because b precedes x and x has already
been reported. Thus at most e **distinct insiders** participate in
improving exchanges crossing any one threshold, even if the number
of exchange edges is much bigger. Taking the threshold at x gives
d_x ≤ e. For e = 1 repair is exact. This does not give a general
linear solver, since constant absolute excess is expensive to obtain.

The sufficient condition can be much more local. For each outsider
consider only x and its exchangeable insiders. It suffices to have at
most d heavier predecessors there. In particular, suppose a proposed
order interleaves local drains while preserving each local order. If
all improving partners of each x are in its block, the local excess
there bounds d_x. More generally add the number of improving partners
outside its block. This states the cross-block obligation explicitly.
Ignoring it would allow arbitrary interleavings of singleton blocks
to claim zero error.

For an example where the global and local conditions differ, take a
direct sum of parallel pairs. Put all expensive members first and all
cheap ones last, with the two bands strictly separated. Greedy has
maximum possible rank deficit at the middle threshold but d = 1.
The same repair works on the connected forward staircase when B
takes either member per level. A later-level insider cannot exchange
for an earlier outsider since the earlier prefix is full. An earlier
insider is cheaper. Thus only the partner can be an improving exchange.

## Random pairs

Blind random matching is weak on the paired staircase if we rely on
direct comparisons alone. Even granting the order between levels, a
uniform perfect matching on 2m labels compares an expected m/(2m−1)
true pairs. No chain through a different level can order two adjacent
partners. This is a bound for that comparison scheme only.

A different experiment is to choose a random transversal of supplied
pairs when every transversal is a basis, then use the nomination
operation. The matroid supplies the neighbourhoods. The random choice
affects which neighbourhoods we see. On the forward staircase every
choice works.

On a balanced uniform matroid the same approach can stall. Pair
consecutive true ranks, and orient each pair independently by a fair
coin. Every insider compares against every outsider. The cheapest
missing winner is first or second, so at most one insider nominates
itself and everyone else nominates the same outsider (for r ≥ 2).
Many insiders can be true winners without nominating themselves.
This is a case for weight selection. One research target is to choose
local drains or candidate bases adaptively so that either we get many
distinct nominations or learn where a weight split would be useful.

[LocalRepair.lean](../../LinearMatroid/LocalRepair.lean) checks the hyperplane
safety implication, the collision witness and distinctness under the
local bound one. The quantitative counting and application to drains
are written proofs. [scripts/check_local_repair.py](../../scripts/check_local_repair.py)
enumerates all binary representations [I|A] with A three by three
and every ordering of their six labels.

[Suspending nominees](NOMINATION.md) handles the other direction of
the load bound. It suffices to find a basis with a constant fraction
of rows each admitting only a bounded number of cheaper outsiders.

[Replacing the heaviest row in every nomination group](../repair/PREFIX_REPAIR.md)
gives a simultaneous legal exchange that decreases every positive
prefix deficit, with no restriction on collisions.
