# How far does a lazy pivot buffer need to descend?

A static version of the buffered treap idea works for every matroid.
It has an instance-sensitive bound and an especially short average-case
proof. Only weight comparisons count. Break ties by label.

For the streaming example that motivated this structure, see
[prefix medians](../heaps/PREFIX_MEDIANS.md). It bounds the lifetime comparison
cost of an arrival by tracking future visits to old pivot intervals.

[Order entropy](../entropy/ORDER_ENTROPY.md) gives a deterministic median-pivot
variant with O(n + log(n!) − H) expected comparisons for orders of
entropy H, including uniform orders followed by adversarial edits.

## The query that forces a buffer

A buffer contains an unordered set S in a minor N. We want the minimum
basis. Before pushing anything, delete loops and contract coloops, recording
the latter as winners. These are exactly the elements whose membership
is forced without more information about the order within this buffer.
Indeed, any basis can be made optimal by putting it first.

If anything remains, choose a uniformly random pivot z. Compare each
other remaining label with z once. Write L and H for the lighter and
heavier sides. Recurse on the restriction to L and on the contraction
by L ∪ {z} restricted to H. Take z iff it raises the rank of L.
These calls are independent in the sense that neither needs the other's
answer. Greedy spans each prefix, so the contraction needs only the set
of earlier labels. The same rule applies recursively.

One can assign independent continuous random priorities at insertion
and use the least priority still active in each buffer. Given the
previous pivots and partitions, unused relative priorities in each
child remain uniform. [The prototype](../../scripts/lazy_basis.py) draws the pivot
when needed instead. This is an offline algorithm. It makes no claim
about inserting into an already queried tree or updating old answers.

## An invisible stopping boundary

Fix x and order the other elements by weight. Unless x is a loop or
coloop, there is a first label y whose addition to the prefix spans x.
Write d(x) for the absolute distance between their positions in the
full order. This is a distance in ranks, independent of weight units.
Greedy takes x exactly when x precedes y.

**A buffer containing active x still contains its original y.** To see
this, track the Boolean function on other labels that says whether
their set spans x. Removing a loop or contracting a coloop other than
x does not change this function on the remaining sets. For the latter,
adding the coloop raises both ranks in the test by one. Neither kind
of removed element can cause the first transition. Restricting to the
lighter side truncates the prefix sequence. Contracting the lighter
side including the pivot starts it later. If the transition is lost,
the function on prefixes is constant, so x is a loop or coloop by its
values at the empty and full prefixes. Otherwise the same y causes
the transition. This proves the assertion by induction.

Thus a pivot anywhere between x and y, endpoints included, settles x
by the next test. We never compute y. We may discard a whole buffer
even though its elements occupy many different gaps among future pivots.

## Uniform input orders on any fixed matroid

**Theorem.** The expected cost is at most 4n comparisons when the input
order is uniform, averaging also over random priorities.

At a node with m active elements, condition on the order of all labels
except x. Its insertion position i is uniform from 0 through m−1.
Independently, the pivot rank t is uniform on the same range. Let b
be the zero-based position of y in the order without x.

* If t ≤ b, every i ≤ t places x at or before the pivot and y after it.
* If t > b, every i ≥ t places x at or after the pivot and y before it.

At least min(t,m−t) of the m positions therefore settle x. Sum over x
and average over the conditioning orders. At rank t we expect to settle
at least min(t,m−t) labels. Summing over t gives floor(m²/4), so four
times the expected number settled pays for the m−1 comparisons.

For recursion, condition only on the partition sets and pivot identity,
**not** the orders used in the per-label argument. The internal orders
are again uniform. The loop and coloop tests depend only on the minor,
so deleting the settled labels preserves uniformity. Induction proves
the claim. Randomising label names together with their matroid incidences
does not turn adversarial weights into this distribution.

## Fixed weights and random priorities

**Theorem.** For any fixed input order the expected number of comparisons is

    O(n + ∑ₓ log₂(n/d(x))),

summing over initial nonloops and noncoloops. This includes interleaved
instances where no single threshold solves everything.

Here is why discarding resolved pivots does not invalidate the analysis.
Let Mₜ be the sum of squared active buffer sizes at depth t, after forced
removals. Conditional on a buffer of size m, its children contribute at
most the average of j²+(m−1−j)² over uniform j, namely
(m−1)(2m−1)/3 ≤ 2m²/3. Hence E Mₜ ≤ n²(2/3)^t.

At depth t call an active label far if d(x) ≥ n(3/4)^t. Each buffer
with a far label spans an interval of at least that length in the
original order, since it still contains the witness. Intervals of
different buffers at the same depth are disjoint, even if some labels
have been removed from their interiors. At most (4/3)^t buffers qualify.
Cauchy–Schwarz and Jensen bound their expected total population by

    √((4/3)^t E Mₜ) ≤ n (8/9)^(t/2).

This sums to O(n). Each remaining label can be near for at most
ceil(log base 4/3 of n/d(x)) depths. Charge a scan at most one unit per
active label. This proves the theorem without assuming that the retained
pivots form a random treap on the *original* ground set.

## Where this still loses

On the [forward staircase](../heaps/PIVOTS.md), in the maximum-basis convention,
each private pair consists of adjacent exchangeable labels. Swapping
them changes both memberships. Until one of them is pivoted, the two
orders give identical comparisons, so neither label is forced. Every
pivot settles its pair and leaves all other pairs intact. A buffer
of a pairs costs 2a−1 and splits into at most two children. Before
depth t at most 2^t−1 pairs have been pivoted. Thus Ω(n log n)
comparisons are necessary for this particular buffer discipline, even
with ideal pivot choices. Comparing the partners directly bypasses it.
This argument does not cover selective flushing of only part of a buffer.

[LazyPivot.lean](../../LinearMatroid/LazyPivot.lean) verifies the insertion
position count and the four-credit inequality given the separation
rule. The matroid argument, conditioning and fixed-input bound are
written proofs. Run `python3 -B scripts/lazy_basis.py` for direct greedy checks
and exact rational mean-cost recurrences on small binary examples.

A related data-structure reference is [Sandlund and Wild, Lazy Search
Trees](https://arxiv.org/abs/2010.08840). Their queries include rank
and selection. The stopping test here asks about forced basis membership.
No claim of priority is intended.
