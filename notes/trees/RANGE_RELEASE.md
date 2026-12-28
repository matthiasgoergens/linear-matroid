# Persistent prices for interval releases

[Laminar slot neighbourhoods](../heaps/SLOT_TRANSPOSE.md) admit linear-time
recognition and assignment from interval endpoints alone.

[Skipping nested stretches](../heaps/SLOT_CROSS.md) gives linear total time when
strict containment depth is bounded among jobs involved in crossings.

[Peeling outer windows](../heaps/SLOT_LAYERS.md) gives deterministic linear
total work for priced unit slots at bounded strict containment depth,
including a full assignment. Short windows can nest more deeply.

[Changing resolution](RESOLUTION.md) charges interactions by rank
loss at each scale. It gives expected linear comparisons under a
summability condition on arbitrary matroid partitions, or on job
window lengths, and a related bound for matrix approximations.

[Repair at increasing radii](../repair/RADIUS_REPAIR.md) gives expected linear
comparisons for matching and linkage networks with controlled growth.
The graph condition only concerns the original presentation. Each
recursive minor can use a larger radius.

[Hidden landmarks](LANDMARKS.md) give one linear comparison pass for
all distance scales. Outside one small exceptional set, unresolved
interval quota exchanges have short paths in the closure time tree,
even if they span many slots.

[Local prices](PRICE_BRIDGE.md) allow arbitrarily scrambled weights
on both sides of a nested exchange matching. One deterministic
transcript serves monotone price assignments on every interval.

Suppose every job has an interval of allowed slots. We pay for the slots
we occupy, with one job per slot. Assume all jobs can be placed.

**Theorem.** On n slots, an exact minimum-cost set of occupied slots
takes expected O(n (1 + log* n)) weight comparisons for every input.
This includes arbitrary crossings with no [stabbing assumption](PREFIX_UNIONS.md).
It also works for minimum bases of matroids given by upper quotas on
arbitrary intervals. All unweighted computation is free. The extra
iterated logarithm remains.

The main tool is a deterministic approximate priority queue with a
different interface. The keys sit in a public array. Each extraction
specifies an arbitrary interval, possibly chosen from previous replies.
The guarantee is on the **remaining** keys, even if we stop early.

## A single order explaining all the replies

Use distinct positive priorities (true ranks with public tie breaking,
never computed). Each operation removes one live label from its range,
which must contain a live label. For any fixed δ > 0 we arrange that
at any stopping time there is a synthetic priority order satisfying

* Every removal took the minimum then available in the requested range.
* Priorities only increased. At most δn **still live** labels increased.

Break synthetic ties by removal time, live labels last, then by label.
There is no lifetime error bound. The explaining order need never be
computed. We spend Oδ(n) comparisons preparing the array and
O(1 + log* n) per query. A union of d intervals costs d times as much
per query, after making its intervals disjoint.

### Static packs

Pad to a power of two N < 2n with empty positions (handle n = 0
separately). At a node v of height h in the complete binary tree,
partition its labels into packs of capacity

    q_h = max(1, floor(2^h / (C (h+1)(h+2)))),

where C is an integer at least max(1,2/δ). These capacities never
decrease. Start with singleton leaves. Sort the two children's packs
together by their maxima and greedily concatenate consecutive packs
until the next would overflow, then start another. Keep these lists
forever, including representatives whose labels have since been removed.
Write a_v(x) for the maximum of the pack containing x. It can only
increase on the way to the root.

Two consecutive output sizes sum to more than q_h. Thus there are
O(C (h+1)²) packs at v, including when the unfloored capacity is small.
Even all pairs of child representatives cost Oδ(n) summed over the
tree, since there are N/2^h nodes at height h.

### One tag per node

Decompose the query into maximal contained dyadic blocks. Ignore blocks
with no live labels. For each participating block v compute

    raw(v)   = min a_v(x) over live x in v
    offer(v) = max(raw(v), tags on all strict ancestors of v).

Tags start at zero. Emit the least offer e, taking any live x from a
pack attaining the winning raw minimum. **Record raw(v) on every
participating v**, using values before removal. Raw minima never
decrease. Recording e instead could import an unrelated representative
from the opposite end of the range into a local comparison table.

Give the removed label priority e. At stopping time give each live y
the maximum of its true priority and all tags on its path.

Why does this work? For every y still waiting in the query, some tag
on its path now reaches e, either the new local tag or an old ancestor
tag. And every future removal of y respects every such tag. Indeed,
when taken from block w it explicitly sees tags strictly above w.
A tag at or below w was a raw minimum when y was live, hence at most
a_w(y), which equals the winning raw minimum. This also proves that
the removed label's priority never goes below its true one. The tie
rule now gives exactly the claimed minimum property.

### Why only one pack per node pays

For a raised survivor y let t be the maximum tag on its path, attained
at v. Then a_v(y) ≥ t. Walk up from y to the **first** node u whose
representative reaches t. Charge y to u. The important equality is

    t = max(tags at u and above).

Indeed v is at or above u. Thus all labels charged to u use the same
threshold, even if their queries were different. Their child pack
representatives were below t and their output representatives at least
t. Only one consecutive output pack can straddle this cut. If q_h = 1
no crossing is possible. Otherwise we charge at most q_h labels. In
total this costs at most

    (N/C) Σ_{h≥1} 1/((h+1)(h+2)) ≤ δn.

### Comparing the offers

The first live pack in a sorted list gives its raw minimum for free.
The remaining issue is how to avoid comparing all O(log n) offers.

Partition the heights into bands [a,b), starting at a = 0. Take
b = a+1 below 256, and b = floor(2^(a/10)) thereafter, clipping at
one past the root. Two unclipped large steps reach at least 2^a,
so there are O(1 + log* n) bands. This is an asymptotic saving.
Until the root reaches height 256 every height still gets a separate
band, leaving logarithmically many bands on practical instances.

For each node at height a, sort all representatives on its upward
path in the band **and their siblings' representatives**. The list
has Oδ(b³) entries. Even by all pairs the total cost is linear since

    Σ_bands (N / 2^a) Oδ(b⁶) = Oδ(n).

For each interval use the two endpoint paths. Assign each canonical
block to an endpoint inside its parent (the root can use either).
It is on that path or a sibling, with all strict ancestors on the path.
Within one path and band the table therefore gives, for free,

* the largest path tag in the band,
* the minimum assigned offer ignoring tags above the band, if any.

All omitted upper tags are common to those offers. Scan top down,
maintaining their running maximum f. Clamp the band minimum once,
since min_i max(f,x_i) = max(f,min_i x_i), retaining a witness.
Combine the resulting minima across bands and paths. Each band takes
only constantly many comparisons per path. Updating tags needs none.
This is a comparison bound, with no bound here on table lookup work.

## From a queue to predictions for matroids

Consider a public sequence of matroids of ranks 0 through r on the
same labels. Suppose each step preserves all old greedy winners for
every strict order. Given an old optimum F, the next optimum is F plus
the cheapest label extending F to a basis of the next matroid. Indeed
it contains F and any cheaper extension would improve it.

Whenever the feasible unused extensions are the live part of a union
of d intervals in one public layout, ask the queue that query. At
the end replay the entire construction under the one explaining order.
Induction proves we found its optimum. Every true greedy winner still
live with unchanged priority would still win, since its cheaper set
only shrank. Hence at most δn true winners were missed. In particular
there is no need to identify which removals were inaccurate.

Every matroid has such a sequence by rank truncation. The restriction
is the geometry of the extension queries. For exact optimisation one
also needs predictions on recursive minors, allowing reversal and
complement for their duals. With δ = 1/96 the [repair recursion](../repair/PREDICT.md)
then gives expected O(d n (1 + log* n)) comparisons, since expected
total recursive volume is at most 32n and no subproblem is larger
than the input. A prediction of basis size has the same number of
misses after complementing both answers.

## Interval jobs give one interval per query

Take the transversal matroid on slots matchable to distinct jobs.
Introduce the jobs in any order. To see preservation of winners,
temporarily add a private slot p usable only by the new job.
Contracting p gives the old matroid, deleting p gives the new one.
A greedy rank increment after adjoining p implies the same increment
without p by diminishing returns.

Maintain a matching of the chosen slots. Start from the new job's
window. Whenever a matched slot is reached, add its owner's entire
window. Each addition meets the current interval, so the result is
an interval. Its unused slots are exactly the possible extensions.
A path to any such slot lets us reassign along it, and conversely the
difference from a matching on an extended set contains an augmenting
path from the new job to the added slot. Thus d = 1.

## Why the recursion stays inside the class

[Batch contraction](INTERVAL_CONTRACT.md) gives an explicit sweep
for contracting any set of slots in O(n log(n+1)) total time and
linear space without a rank table.

In the dual, a set S of slots is independent when all jobs can be
assigned outside S. By Hall this is equivalent to

    |S ∩ I| ≤ |I| − number of windows contained in I

for every interval I. Necessity is immediate. For sufficiency split
the union of any subfamily of windows into interval components and
sum their bounds. Interval quota matroids are minor closed. Erase
deleted positions, and for contraction subtract the occupancy of a
basis of the contracted set from each bound before erasing those
positions. Intervals stay intervals in the compressed order.

Conversely take any matroid described by interval quotas. Replace
them by true ranks on all intervals, which preserves independence.
Write g(i,j) for interval size minus rank, zero on empty intervals.
Create the following number of jobs with window exactly [i,j].

    g(i,j) − g(i+1,j) − g(i,j−1) + g(i+1,j−1)

For a singleton use its nullity. Nonnegativity follows by rank
submodularity on the two intervals obtained by dropping opposite
ends. Summing over all subintervals telescopes to g(i,j). The Hall
test above therefore recovers precisely the original independence
system, and the empty set passing the test ensures feasibility.
This supplies both orientations on all recursive instances.

## Checks

[RangeRelease.lean](../../LinearMatroid/RangeRelease.lean) checks tag
protection, the first crossing with its common threshold, exclusion
of a second straddling pack and the band clamp identity. The global
count, queue construction, matching reduction and runtime analysis
are written proofs. Run `python3 -B scripts/check_range_release.py` for
2,000 seeded matching tests against an independent deletion oracle.
The checker deliberately enlarges packs to exercise errors and checks
short-band catalogue answers against direct scans. It rebuilds tables
for testing and does not measure the asymptotic cost.

## Why not skip the low bands by rounding the query?

Here is a trap even with length Ω(n) windows. Index slots from zero.
For m jobs take 6m slots and in order i = 0,...,m−1 use closed windows

    [2i+1, 6m−1−i].

Give the left and right endpoints respective costs 2i+1 and 2i+2.
All other slots cost more than 2m. The optimum uses all left endpoints,
since each is its job's unique cheapest slot and these are distinct.

Compute exact alternating reachability, then round the left end of the
**query** up to an even position and take the actual minimum in the
rounded range. This selects every right endpoint. Inductively all
previous selections lie strictly to the right of the new window,
so no reassignment enlarges it. Rounding hides precisely the cheapest
slot. The prediction misses m winners, though each cut moved one slot.

In fact even rounding the **job descriptions** and completely reoptimising
fails. Each right endpoint becomes its job's unique cheapest slot.
So the two optimal bases are disjoint although **on every subset of
slots the two ranks differ by at most one**. To see this, take any
matching in the original instance, drop the slot assigned to job zero
if present, and move each other assignment from job i to job i−1.
The rounded window of job i−1 contains the entire old window of job i.
The reverse inequality follows by inclusion. Thus even uniform
additive rank control from a Hall argument would be insufficient
for membership prediction. This example also uses a chain of windows.

The Lean theorem `shiftMatching` proves the matching transfer for
arbitrary duplicate-free lists of slots. The checker verifies both
optimal bases for m from 1 to 23.

[Uncrossing](UNCROSS.md) shows that the disagreements between any
two possible optima admit a noncrossing matching of reversed comparisons.

## Which scheduling problem and which measure?

For example, three unit jobs can use slots [1,3], [2,4] and [4,5].
With slot prices (8,2,7,3,1) take slots 2,4,5 for a total of 6.
Every job must run and the price depends only on the slot. The
windows may cross. This differs from choosing profitable jobs with
fixed start and finish times.

In matching terminology this is **right-weighted convex bipartite
matching** with every left vertex covered. A minimum basis identifies
the paid slots. An assignment can then be found without comparing
prices. With m jobs, n slots and e eligible job-slot pairs,
[Katriel (2008)](https://doi.org/10.1287/ijoc.1070.0232) gives
O(e + n log m) total time for the left-perfect problem.
[Plaxton (2013)](https://www.cs.utexas.edu/~plaxton/pubs/2013/texas_16.pdf)
gives O((m+n) log²(m+n)) total time on a broader class with compact
input. One can enforce maximum cardinality first by a sufficiently
large common bonus. The faster special case for weighted jobs puts
weights on the opposite side.

Sorting the prices and using matroid greedy gives O(n log n)
price comparisons immediately. The written bound here improves on
that comparison benchmark. The cited total-time bounds do not
establish how many price comparisons are necessary. We claim neither
a total-time improvement nor literature priority.

## A deterministic sweep in total time

[scripts/slot_sweep.py](../../scripts/slot_sweep.py) computes the exact occupied set in
O(n + m log(m+1)) total time and O(n) space for m feasible jobs on n
slots, using only the endpoints and the slot prices. This separate
algorithm bypasses both the approximate queue and recursive repair.
It does not attain their smaller general comparison bound.

Use half-open windows and process jobs by nondecreasing deadline
(bucket sort). Let F be the occupied slots for the jobs so far. Keep

    D(t) = |{x in F : x ≥ t}| − |{old jobs with release ≥ t}|.

This is nonnegative by feasibility and D(0)=0. For a new window
[l,r), let z be the last zero of D at or before l. **The eligible
extensions are exactly the unused slots in [z,r).**

Indeed an added slot x must be below r because all deadlines are
at most r. By the interval Hall test above only intervals containing
the new window can become deficient. Their right endpoints can be
trimmed to r without changing any counts. Thus for every t ≤ l
we need D(t) + [x ≥ t] ≥ 1. This is precisely x ≥ z. By preservation
of greedy winners, choosing the cheapest eligible extension maintains
the optimum. Update D by adding [t ≤ x] − [t ≤ l], a unit signed
change on one interval. No job assignment needs to be maintained.
If an assignment is wanted at the end, give each job in deadline
order its earliest available chosen slot in its window. Swapping
with that slot's current owner preserves feasibility.

Only test t at window endpoints and zero. Between cuts no job starts,
so the value at the next cut is at most the value at any intervening
position. Equivalently each Hall test can tighten its left endpoint to
the first release it contains. Group slots between consecutive cuts
and heapify each group. Use a segment tree over groups with a lazy
range add and subtree minimum for D, and separately the cheapest
remaining slot. Search right first for a zero in the allowed prefix,
pruning positive subtrees. The prefix has logarithmically many
canonical nodes and only one successful descent. All tree operations
therefore take O(log(m+1)) per job. Each heap pop takes at most
O(log(n+1)), absorbed since m log(n/m) = O(n). The optional assignment
can use a second tree with counts of remaining chosen slots per group
and lists in position order. Empty input needs only a scan.

For a **linear total time** version the remaining obstacles are concrete.
Even with a constant-time approximate queue, we still need the last
zero queries and signed updates. Zeros can disappear and return.
On windows [0,2), [1,2) choosing slot 1 then 0 changes D(1) from
zero to one and back. A delete-only predecessor structure would lose
that boundary. Moreover the exact repair route would need efficient
minor construction and filtering. The direct exact sweep avoids those
two requirements if its price and boundary operations can be batched.

Run `python3 -B scripts/check_range_release.py` to cross-check the sweep against
the deletion oracle as well as testing the approximate queue.

## A linear sweep in the number of eligible pairs

There is a simpler implementation with no search trees.
For windows [l,r) write e = Σ(r−l), the number of eligible job-slot
pairs. [cached_occupied](../../scripts/slot_sweep.py) takes **O(n+m+e) total time**
and O(n+m) space, including all price comparisons. This gives linear
time in compact input size for bounded average window length, with
arbitrary crossings, unbounded maximum length and arbitrary prices.
For feasible inputs m ≤ n. For dense windows the preceding tree
bound can be better. Choose between them from the endpoints alone.

Use the same deadline sweep. At each boundary t keep D(t) and cache
the cheapest unused slot in [z(t),t), where z(t) is the last zero
through t. Empty ranges have no offer. Initially all caches are empty.
The recurrence is local. If D(t) is zero, clear the cache. Otherwise
combine the preceding cache with slot t−1 if unused.

For [l,r), combine the cache at l with a scan of [l,r). This gives
exactly the cheapest eligible extension by the preceding Hall argument.
Fail if there is none. Mark the chosen x used and repair in increasing
order at

    min(l,x) < t < r.

At each such t add [t ≤ x] − [t ≤ l] to D(t) and recompute the cache
by the recurrence. Earlier entries cannot see the change. At and beyond
r all slack is zero because every processed release and chosen slot
is below r. In particular a reset at r stops propagation.

Why can we afford to start the repair at a distant x? Put Φ = Σ D(t).
It starts at zero, stays nonnegative and changes by x−l. The two
scans together cost at most

    (r−l) + (r−min(l,x)−1) + ΔΦ ≤ 3(r−l)

after adding the potential change. A long left move spends exactly
the distance it moves, paid for by previous right moves. An unsuccessful
last query only scans its own window. Bucket sorting costs O(n+m).
The implementation never has to sum the potential.

This returns the occupied set. To produce an assignment as well,
visit jobs in deadline order, scanning their own windows for the
first remaining occupied slot. The same exchange argument as above
proves correctness and these extra scans cost at most e.

[Lean](../../LinearMatroid/SlotCache.lean) checks the suffix recurrence,
reset and amortised scan count given the potential balance. The
Hall argument and correspondence with the program are on paper.
Run `python3 -B scripts/check_slot_cache.py` for exhaustive binary prices
and window multisets through n = 4 and m = n+1, including infeasible
instances. The random tests in `scripts/check_range_release.py` check both
implementations against the independent oracle.
