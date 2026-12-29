# Parking the few keys that can beat a forecast

[Connected witnesses](../sampling/MIXED_FILTER.md) give deterministic O_k(n log₂(2t))
comparisons when no direct-sum minor has t small connected components
each containing both a long circuit and a long cocircuit.

[Paths with a common cut](../sampling/PATH_FILTER.md) give deterministic O_k(n log₂(2t))
comparisons when a direct sum of t circuits of size k+1 is excluded
as a minor, for every fixed k. The dual exclusion alone also suffices.

[Four-element circuits](../sampling/FOUR_FILTER.md) give a one-sided exclusion theorem.
Excluding a direct sum of t such circuits suffices for deterministic
O(n log₂(2t)) comparisons. The dual exclusion alone also suffices.

Let q nonempty queries be subsets of p keys in an unknown strict order.
We want the exact minimum of every query. Suppose we cannot choose t
queries each with k private keys, meaning keys belonging to none of
the other chosen queries. For fixed k ≥ 1 deterministic

    O_k((p+q) log₂(2t))

comparisons suffice. This is the opposite orientation of the induced
stars in [heavy extrema](HEAVY_EXTREMA.md). Structural work is free.

More generally suppose a public menu of at most 2^D records contains
a simultaneous assignment of integer prices P(Q) between the positions
of the first and kth keys of each query, inclusive. We can solve the
problem in O(k(p+D+kq)) comparisons. Solve queries smaller than k
directly and omit them throughout. The algorithm receives neither
prices nor ranks. Reverse the order for maxima.

## How to get the menu

Use the [interval argument](../prices/CIRCUIT_PRICES.md#1-intervals-with-weak-precedence-constraints).
For each Q take its first k keys S(Q). Send their per-key multiplicities
across all queries using at most p+kq bits. This recovers every S(Q)
since those choices uniquely minimise total position, and anything
with the same counts would tie. Draw an arc from Q to R for distinct
queries if Q meets S(R). The first position in Q is at most the kth
in R. An independent t-set would have k private keys per query.
The interval argument therefore provides the required menu with
D = O(p+kq+q log₂(2t)). Briefly, repeatedly select a remaining query
of smallest right endpoint, giving that point also to all its incoming
neighbours and removing the group. The points are nondecreasing.
For indegree d there are at most (t−1)(2d+1) choices of degree at most
d by greedy independent set extraction. Sending d in unary, the index
in that list and the monotone points gives the stated bound.

## When to leave a key alone

Maintain a sorted chain of inserted keys. Each pending key x has
strict lower and upper endpoints a(x), h(x) in the chain, initially
the two sentinels. We use the same symbols for their true positions,
with sentinels at 0 and p+1. Only their relative order is public.

A pending x is active if some open query Q containing x has at least
k **pending** members y with h(y) ≤ h(x), including x itself.
Otherwise park x. Recompute this designation freely. In any open
query fewer than k pending keys are parked. Otherwise the parked
key of greatest upper endpoint would be active.

Choose an active x of least lower endpoint a and any witnessing Q.
Check the pending members y of Q with a(y) < a against a. There are
fewer than k since they are parked. Also inspect the earliest inserted
member of Q if any. If any checked member is at or before a, find
the minimum among the checked members and close Q. Everyone else
comes strictly later. Otherwise we have earned a probe of x, with

    a < P(Q) < h(x).

Indeed every member of Q is after a, and the k pending witnesses
are strictly before h(x). Count only pending witnesses to keep the
right inequality strict. If no key is active, finish every open query
with its fewer than k pending members and its earliest inserted key.

## How to be wrong only a few times

For each record take

    T(x) = max { P(R) : x in R and P(R) < h(x) }.

Use **all** original priced queries, including closed ones. At a probe
discard records with no such price or T(x) ≤ a. The true record survives
by the preceding check. Each record also guesses the absolute positions
of chain insertions using the [binary tree of ranks](../general/SPAN_FORECAST.md#predicting-slots-during-insertions)
at 2p+1 bits. It votes for the slot immediately before T(x), with
exactly the chain positions strictly below T(x) on the left.

Choose the first slot reaching cumulative weight 3/4 and compare x
against its endpoints. On a hit insert x, updating the rank trees.
On a miss use the following rules.

* **Left**, x precedes the left pivot z. Lower h(x) to z. Halve the
  weight of every record voting at or right of the chosen slot.
  If this penalises the true record, then position(x) < z < T(x).
  Charge one query R attaining the maximum. Key x is among the fewer
  than k keys of R strictly before its price. The same incidence can
  never pay again since h(x) is now below that price.
* **Right**, x follows the right pivot z. Raise a(x) to z. Quadruple
  the weight of records voting strictly right. If the true record
  receives no boost, T(x) ≤ z. No future probe of x is possible.
  Its upper endpoint can only decrease, so no incident price strictly
  below that endpoint can again exceed its lower endpoint.

Thus an incorrect guess in one direction spends a key-query incidence,
and in the other direction ends the search for that key. These charges
need no identification of the true record during execution.

Normalise initial mass to at most one using uniform code lengths.
For any finite prefix choose the actual price record and a compatible
rank tree. With L left misses, R right misses and B true boosts,

    2^(−D−2p−1−kq) 4^B ≤ total mass ≤ (7/8)^L 2^R,
    R ≤ B+p.

Indeed at least 1/4 of the mass is halved on the left and at most
1/4 quadrupled on the right. Hence L+R = O(D+p+kq). There are at
most p hits and q closures. Each visit costs O(k), including repeated
checks even when they do not close Q. This proves termination and
the claimed bound.

## What this gives for matroids

At any given basis F take the fundamental supports of outsiders as
queries on F, omitting loops. If t queries have k private keys each,
contract F outside the chosen keys and retain just the chosen keys
and outsiders. Each outsider now has precisely its k private keys
as support. This gives a direct sum of t circuits of size k+1 by
rank additivity. Excluding that minor therefore permits deterministic
linear filtering at fixed k,t for **any** supplied sample basis, by
finding the maximum in each support and comparing the outsider to it.
The [two-exclusion proof](../sampling/STAR_FILTER.md) also needs a way
to choose a small sample before its optimum is known. The present
argument alone does not supply that choice.

[Lean](../../LinearMatroid/ParkedExtrema.lean) checks the bound on parked
keys and blockers, strict price bracket, individual penalty and terminal
miss inequalities, and the budget given the mass recurrence. The menu,
algorithmic invariants across the whole run and matroid application
are written proofs.
