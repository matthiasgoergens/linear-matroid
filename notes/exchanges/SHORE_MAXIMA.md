# At most m maximum searches above a basis

Suppose W meets every [possible exchange](SWAP_COMPONENTS.md) of a
matroid under a public strict comparison order P. We minimise and
break ties publicly. Write C = E−W and m = |W|. Assume W is an ideal,
so no outside label is required before any W label. Write h for
the maximum number of elements in a chain of C.

**Theorem.** First optimise the restriction to W. Then at most m
nontrivial maximum queries suffice, using at most mh additional
comparisons in total. Each query involves a single outside label
and some remaining labels of W. Within each round the groups are
disjoint. If W is already a basis, skip the restriction solve.

In particular a basis meeting every possible exchange and forming
an ideal gives a deterministic linear bound for bounded h, even if
there are vastly more outside labels than basis elements. We charge
only comparisons. Searching rank tables and finding a suitable W
can be expensive.

## Start with a basis

Run greedy conceptually with W in true order first, followed by C
in a public linear extension. Only the optimum basis of the restriction
is needed, since the prefix spans W. Keep the comparison transcript
of the restriction solve.

* W losers remain losers by diminishing returns.
* C winners remain winners. For an outside label the decision can
  only improve as its W prefix shrinks by inclusion. This follows
  from [the context argument](PROJECTED_SHORE.md#1-what-a-fixed-w-prefix-tells-us),
  which uses only the exchange cover.

Delete the first set and contract the second. The remaining W labels
form a basis B since together with the contracted labels they were
the extreme-order basis. Throughout, take transitive closure before
removing any labels. Fixing certified bits preserves the exchange
cover by the [adjacent swap lift](SHORE_LAYERS.md#one-operation).

## A round

Use C for the remaining outside labels. Take all its minimal labels
as the frontier. For each frontier label x let D(x) be its fundamental
circuit against B with x removed, empty for a loop. A subset of B
spans x exactly when it contains D(x). Put

    K(x) = {w in D(x) maximal in D(x) under P with w not <_P x}.

Find the maximum of K(x) together with x. If K(x) is empty this
costs nothing. The following updates are simultaneous.

| Maximum | Contract | Delete |
| --- | --- | --- |
| x | all of K(x) | x |
| w in K(x) | x | w |

Why does the test work? In the actual prefix before x keep just
its B part. This is still an ideal where x is available, since B
is an ideal and x is on the frontier. Its decision is unchanged
by [locality](SWAP_COMPONENTS.md#exact-final-round). Thus x wins
exactly when some member of D(x) is later than x. In that case the
last member of D(x) belongs to K(x), so we find the heaviest member
of the full circuit. That member loses.

Two facts justify the stronger updates and the cost.

**Disjointness.** For w in K(x) take the ideal S consisting of B
minus w and its strict successors. All prerequisites of x lie in S,
as otherwise w would precede x. The whole support except w lies in
S by maximality. Thus x raises rank over S and becomes spanned
after adding w. Two frontier labels sharing w would be parallel
nonloops after contracting S, both available there. This is a
forbidden outside exchange.

**Permanent winners.** Suppose w in K(x) is cheaper than x. Enlarge
S to T by adding the actual strict prefix of w. The B part stays
unchanged and x remains available. By locality x still raises rank
over T. Adding w still spans x, so w must raise rank over T. By
diminishing returns it raises rank over its actual prefix. This
proves that w wins even if some other member of K(x) loses to x.
In particular when x is the maximum we may contract the entire group
of basis labels.

## Restart and charge

To see that the surviving basis labels still form a basis, exchange
winning frontier labels into B in decreasing order of their displaced
labels. These labels are distinct by disjointness. The next original
circuit is intact because all earlier displaced labels were heavier
than its maximum. Hence each exchange is legal. The new basis contains
all labels to contract and none to delete. This ordering is only for
the proof.

Retain just comparisons certifying each maximum, close transitively,
and take the fixed minor. The proof works on every extension of those
certificates. No arc added in this round leaves a surviving outside
label, and none of these labels could reach the frontier or B before
the round. The remaining outside order is therefore unchanged and
the remaining basis is still an ideal. After at most h rounds C is
empty. Return the contracted winners and the residual basis.

Each nonempty K retires at least one distinct basis label forever.
Thus there are at most m such queries. Each round costs at most m
comparisons by disjointness. More precisely, if t rounds contain
nontrivial tests, the total cost after normalisation is at most

    mt − t(t−1)/2,

since each such round permanently reduces the next budget by at
least one. The uniform example below attains equality for direct
scans. Queries where x is largest together
cost at most m over **all** rounds.

## Both sides and the general bound

Use the partition of [the layer theorem](SHORE_LAYERS.md#scheduling-the-layers).
First settle the b outside labels strictly between W labels by the
same middle solve as there. Then simulate the entire upper side with
the lower side placed first, applying the theorem above in the
contraction of the lower side. Commit only the upper bits. Solve
the remaining problem in the dual with reversed priorities, where
W is now an ideal. The exchange graph reverses by complementing
adjacent-swap bases. For m positive this gives expected

    O(m (L(m) + h) + m log₂(2+b/m))

comparisons, where L(m) = (1+log* m) log₂(2+2 log* m) comes from
[general optimisation](../general/FUTURE_TREES.md). The logarithmic
term can be dropped when all comparable pairs in the middle outside
set have a W label between them. This replaces the previous product
of height and L by a sum. For large heights compare also with
[two extreme orders](FREE_SHORE.md).

## What would faster maximum queries buy?

For fixed initial data after normalisation, record only each
nontrivial maximum identity, using a public order within rounds.
There are at most (1+h)^m possible transcripts. Indeed on a path
pad the query sizes to m with ones. Their sum is at most m+mh.
By AM–GM their product is at most (1+h)^m. Splitting unit mass
equally among the possible children at every query gives each leaf
at least the reciprocal of that bound.

This count alone gives no comparison upper bound. Even a single
maximum can require m comparisons. At the other extreme take the
uniform rank-m matroid, m incomparable basis labels and an unrelated
chain of m outsiders. On inputs where the whole chain comes first,
the procedure reports the basis labels in decreasing order. Every
permutation occurs, forcing Ω(m log m) comparisons to reproduce the
transcript, though the answer on this family is constant. A single
comparison of the last outsider to the cheapest basis label after
finding that minimum certifies the whole answer on these inputs.
The distinction matters for efforts to skip repeated searches.

## Verification boundary

[Lean](../../LinearMatroid/ShoreMaxima.lean) checks the common pivot,
disjointness, the rank test, filtering the maximum and permanent
winners, assuming the stated fundamental support property. The
numerical schedule theorem `charge` checks the query count, the cost
of losing outside tests and the sharper triangular bound given the
per-round size and retirement equations. Connecting the iteration
and simultaneous basis exchange to that schedule is a written proof. The [checker](../../scripts/check_shore_maxima.py) tested all
20,213 extensions of 180 seeded six-label binary and uniform examples,
including 3,161 multiround runs, plus all 120 basis orders of the
five-element sorting example. It checks every reduced cover, the
basis invariant, the charging bounds and agreement with full greedy.
