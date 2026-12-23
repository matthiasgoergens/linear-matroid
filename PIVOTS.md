# When does random pivoting take linear comparisons?

These results follow up the randomised solver investigated on the
separate randomised branch. Everything here concerns upper quotas,
with a strict priority order after tie breaking. All bounds count
weight comparisons.

## Four credits per incidence

Let I be the sum of the sizes of the quota supports. Equivalently,
charge each element once for every quota on its path to the root.
A forest of depth h has I ≤ nh when depth counts quota nodes.

**Theorem.** Uniform random pivoting takes at most 4I comparisons
in expectation on every fixed input. In particular the algorithm
is linear for bounded depth, even with unbounded branching. It is
enough that the *average* number of quotas per element is bounded.

Here is the precise variant. Work bottom up, computing each node's
available size as its local population plus the sum of child ranks.
Its rank is the smaller of its quota and its available size. Erase
every quota at least as large as its available size. Such a constraint
is redundant by the bounds from below. Delete loops under zero
quotas and accept elements outside every remaining constraint.
Solve the remaining maximal supports as separate components.

In a component of size s pick one uniformly random element and spend
s−1 comparisons to put the pivot and all heavier items in H, all
strictly lighter items in L. Solve H first and deduct its winners
from all capacities before solving L. This is greedy in two consecutive
ranges. If L is empty remove the pivot before recurring. This is safe
because the binding root has more available elements than places.
A maximum independent set below it can omit any one specified item
when truncated to the root quota. In particular greedy rejects the
lightest item.

**Why the root pays.** Let t = |L|. After normalising both recursive
calls, the current root quota survives on at most one side.

* If the heavy winners fill the root, L consists of loops.
* Otherwise the root was slack on H and is erased there.
* For t = 0 there is only the smaller heavy call.

The root therefore loses at least min(t,s−t) incidences. Every other
quota may be copied to both sides, but its two supports are disjoint
subsets of the old support. Normalisation never increases this sum.
This counts original quota identities even if two residual supports
happen to coincide.

Now t is uniform on 0 through s−1. The sum of the guaranteed losses
is floor(s²/4), by adding the two sides of the triangle. Thus four
times the expected decrease in I is at least s−1. Induct on the
component size, adding the resulting bounds over the disjoint
recursive calls. No independence between their costs is needed.
One can start counting I after the initial normalisation.

[PivotDepth.lean](LinearMatroid/PivotDepth.lean) proves the local loss
inequality and the summed budget over all pivot ranks, with denominators
cleared. The root survival argument and recursive application to the
solver above are written proofs. The solver needs conditionally
uniform choices. A fixed reproducibility seed alone provides no
worst-input expectation guarantee.

## Staircases and several pivots

Let level i contain two items, both heavier than either item at
level i+1. Prefix i has quota i. There are m levels and n = 2m items.
Consider algorithms that cut the priority order at up to p pivots,
recurse separately on the intervening ranges after contracting all
earlier winners, and use only the normalisation above between cuts.
Allow each pivot to become a singleton or join a neighbouring range.
Require a **fresh charge** of at least s−1 comparisons per nontrivial
component of size s. Direct partition scans qualify.

**Proposition.** For every fixed positive p the cost is Ω(n log n)
on this input, even with perfect pivot choices under this charging rule.

After a cut, any level split across ranges contains a pivot. So at most
p levels are lost. Within a range each intact level contributes one
winner. More explicitly, contracting complete earlier levels subtracts
one place per level. An initial orphaned lighter item is a loop because
its heavier partner used its place. A trailing orphaned heavier item is
free after the preceding capacities are enforced. The remaining complete
levels form a single smaller staircase. The same argument applies if a
pivot is settled separately. There are at most p+1 nontrivial children.

Before round r (starting at zero), at most
p times the sum of (p+1)^j for 0 ≤ j < r levels have been lost,
which is (p+1)^r−1. For every r with (p+1)^r ≤ m/2, at least m/2
levels remain. Each active component of a levels pays 2a−1 ≥ a.
Summing these rounds gives the claim. Variable p gives the analogous
round count, with a separate first-round charge when m is small.

**Why the charge matters.** The comparison graph must connect a
component to determine a full pivot partition from scratch. It need
not acquire s−1 *new* edges if old information is available. For
example, compare within every pair and verify that the lighter member
of each pair beats the heavier member of the next. These n−1 tests
either certify the whole staircase order or fail, in which case one
can fall back to a general solver. On the staircase all subsequent
pivot partitions are free. A lower bound for arbitrary pivot selection
with comparison reuse therefore cannot follow from this input alone.
