# When eligible jobs form a laminar family

Given n priced slots and m compulsory interval jobs, let N(t) be the
set of jobs that can use slot t. Suppose any two of these sets are
disjoint or nested. Recognition and optimal assignment take deterministic
O(n+m) work even if there are quadratically many eligible pairs. For
example [i,3k) and [k,4k−i) for 0 ≤ i < k have all cross pairs crossing
and satisfy this condition. The [two-chain example](SLOT_PAIR.md)
with varying inner endpoints generally fails it.

## From jobs to quotas

Ignore slots with no eligible job. For every distinct S = N(t) impose

    # chosen slots u with N(u) ⊆ S   ≤   |S|.

These quotas are laminar. They are necessary for matching chosen slots
to distinct jobs. For sufficiency consider a subset of chosen slots.
Its maximal distinct neighbourhoods are disjoint, and the quotas bound
the number of slots under each by its size. This proves Hall. We need
m chosen slots in total.

## Linear construction from the interval endpoints

Sort jobs by start using buckets and group into components by overlap,
splitting when the next start is at least the running maximum deadline.
A laminar family of nonempty slot neighbourhoods in one component
must have a single maximal set. Distinct maximal sets would separate
the jobs into groups with no overlapping windows between groups.
Thus some slot serves all jobs. Check that the latest release p
precedes the earliest deadline in each component [l,h).

Within this component the left slots l through p−1 give an increasing
chain of neighbourhoods in forward order. The right slots h−1 through p
give another increasing chain in reverse order. Store the left chain
backwards followed by the right chain forwards in chain order. The
slots under each quota are now contiguous, comprising a prefix from
each chain adjacent to their common boundary.

Here are all the cross-chain tests. For left slot t let f and g be
the minimum and maximum deadlines among jobs released by t. For right
slot u let z be the maximum release among jobs ending after u.

* The right set is contained in the left exactly when z ≤ t.
* The sets are disjoint exactly when u ≥ g.
* The left set is contained in the right exactly when u < f.

The first two tests describe prefixes of the right chain, the third
a suffix. Reject if their union leaves a gap. The prefix lengths are
the count with z ≤ t and h−g. The suffix starts at zero-based index
h−f. The first count uses one advancing pointer as t increases.
For each u the number of left sets contained in its right set uses
another advancing pointer since f is nonincreasing with t. All extrema
and set sizes are running aggregates over endpoint buckets. Each
chain can have repeated sets, so a quota includes all equal sets on
its own side. Emit a row only at the last
slot of each equal run on its own side. An endpoint bucket tells us
whether the next set will grow.

## Solving the quotas

For clarity on duplicates, use the full prefix through the last equal
set on each side. Identical rows can be repeated harmlessly. Process the laminar intervals
bottom up. If descendants already force d rejections and an interval
of length L has capacity q, reject another max(0,L−q−d) most expensive
surviving slots in that interval. This computes a cheapest maximum
cardinality solution by laminar greedy. Indeed after disjoint child
solutions are combined, truncating their direct sum to capacity q
keeps the cheapest q members of its greedy basis. If fewer than m
survive the instance is infeasible.

Emit one copy of the interval per new rejection and use the linear
offline heap solver with prices reversed. There are at most n copies.
Two bucket sorts and a stack suffice for the interval traversal.
Finally use the [linear assignment sweep](SLOT_CROSS.md#recover-the-assignment-in-linear-work-for-arbitrary-windows)
in the original slot order.

[Python](../../scripts/slot_transpose.py) uses integer negation to illustrate reversal
and defaults to a slow test oracle. Pass slot_cross.lean_tree for the
Lean heap bridge. [Tests](../../scripts/check_slot_transpose.py) check recognition,
feasibility and optimality independently by enumeration. The reduction
and cost analysis are paper proofs.
