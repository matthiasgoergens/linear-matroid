# Only improving exchanges need degree bounds

[Parallel screens](ACTIVE_BLOCKS.md) remove the assumption on common labels with a charge for simultaneous pivots.

The [two-copy screen](PIVOT_SCREEN.md) needs the graph on the changed
labels to be paths and cycles. Here the full graph on those labels
can be dense. We use a single copy, return to reciprocal exchanges
and allow linearly many rounds. The trick is to stop paying for
certified labels in the interior of a path.

## Theorem

Minimise in a strict order. Fix a reference basis B of a matroid on
n labels. Write G for the unknown optimum and call B △ G the changed
labels. The other labels are common. A fundamental exchange xy, with
x in B and y outside, is **active** when y is cheaper than x.

Suppose **each label has at most two active neighbours that are
changed**. Then exact optimisation takes expected O(n) weight
comparisons on this input, plus the cost of choosing B. Equivalently
each row touches at most two cheaper winning outsiders, and each
outsider touches at most two dearer losing rows. There is no bound on
inactive exchanges or active edges between common labels.

Only the initial order and reference have this condition. Neither
the answer nor a list of active edges is supplied. Verify the lifted
proposal on the original matroid by [shared extrema](../../THEORY.md#verification-and-sampling),
aborting on inconsistent instructions. Fall back to the general solver
on failure. Interleaving it caps the cost off promise. Structural work
is free throughout.

## Why reciprocal pivots

Every row nominates the cheapest label among itself and its neighbours.
Every column nominates the dearest among itself and its neighbours.
The former always wins and the latter always loses. A non-self target
is thus changed. A changed label never nominates itself.

Pivot on all reciprocal pairs, contracting each column and deleting
its paired row. Each is still reciprocal after the others pivot,
by [persistence](../../LinearMatroid/RankProfile.lean). For clarity,
in a pivot xy an adjacency uv can change only if uy and xv were edges
by the [rank-two rule](CHANGED_PIVOTS.md#why-the-degree-two-bound-survives).
If uv is active before or after that change, the prices satisfy

    y ≤ v < u ≤ x.

Thus **a change of active adjacency requires two active contacts
with the pivot pair**. For another reciprocal pair uv, its own
adjacency cannot change since u preferred v to y. A new column
next to u cannot beat v since it cannot beat y. Dually the column
v keeps its choice. This also proves persistence directly.

The degree promise passes to the residual reference. A row gaining
an active changed neighbour loses contact with y and gains at most
one such neighbour, since x had at most two including y. The column
argument is identical. Contracting a common row or deleting a common
column just induces a subgraph.

## Count the endpoints before paying for them

Keep a set K of certified changed labels, initially empty. Always add
every non-self nomination target to K, retaining earlier certificates.
We may add further certified changes during the round. Write r for
the number of reciprocal pairs among the ordinary nominations.

Every member of K points to another member of K. Ignoring direction
the |K| arrows give |K|−r distinct active edges. Hence the sum of
the unused degrees 2−deg in the active graph induced by K is at most
2r. In particular

* at most 2r members of K have degree less than two, called open,
* at most 2r changed labels are outside K, since each points into K
  and uses a distinct unused incidence.

These bounds apply also after enlarging K by any certified changes
from the round. If any changed label remains, r is positive. Indeed
following nominations among changes strictly improves the price of
the partner on each change of partner, until a reciprocal pair is
reached. Alternatively, if r is zero the counting argument forces a
union of directed cycles with no reciprocal pair, impossible by the
same strict inequalities.

## The comparison cache

At the start all labels are live. We can set aside a certified label
when it has exactly two active neighbours, both certified, and no
other active neighbour. Store those two labels in preference order.
Only live labels initiate new comparisons. Here is the precise invariant.

At the start of a round the stored lists for all labels set aside
are exact. Write m for the number of live labels.

1. Compute ordinary nominations. For a live label use one shared
   extremum on the live part of its neighbourhood including itself.
   Merge with any cached active neighbours by a constant number of
   comparisons. **Cache also the resulting relative preference of
   the two contacts at any vertex about to be set aside.** For a
   label already set aside take its stored first choice. A live label
   has at most two cached active neighbours since they are changed.
2. Add the ordinary non-self targets to K. Recover all active edges
   incident to K. The old lists cover everything involving labels
   set aside. For every live label find its best two neighbours among
   live members of K, using two batches of extrema and comparing to
   itself. The promise makes this exhaustive for active contacts.
   We need not recover active edges between unknown labels.
3. Retire self-nominators as common. Also retire every unknown label
   with an active edge to a member of K having two active neighbours
   in K. Such a label cannot be changed. Within this round retirements
   can be deferred until the pivot step.

For the avoidance of doubt, a cached label can participate as one
operand when merging a live list. The comparisons in this step are
charged to live labels. There is no sweep of the stored lists that
requires weight comparisons.

## Reduce the unknown labels

Use the [pair and projection screen](PIVOT_SCREEN.md) in both
orientations at this **same** reference, without separate pivot plans.

Pair the remaining unknowns within each group with a common nominee.
Their nominees are open by step 3. For rows a,b nominating y ask for
the cheapest element of the cocircuit at b after temporarily replacing
a by y. The two rows both belong to the cocircuit. A return of either
certifies it as common. Otherwise the return is a winning column v
touching at least one row of the pair, say w, and cheaper than both.
Use w as the witness, with contacts y and v. The dual test works on
columns. Only live labels need compete in the shared extrema calls.
Indeed a winning outsider v in this test touches an unknown row
actively, impossible for a label set aside. The original rows a,b
are live. The temporary exchange is local to this query.

In each orientation take all its witnesses W and the set C of their
two contacts per witness, with duplicates removed. Each contact was
either open before pairing or a newly certified changed label, so
there are at most 4r such contacts **across both orientations**.
All are live. For a row witness these are its only two cheaper
winning columns by the promise. Therefore the
[projection lemma](PIVOT_SCREEN.md#the-projection-lemma) keeps every
changed witness among at most |C| candidates, in expected linear
comparisons in |C|+|W|. Retire the rest as common. Use the reversed
dual for column witnesses. The two plans are compatible by correctness.

Add the newly certified changes to K, refresh step 2 and repeat the
saturation retirement of step 3 before pivoting. The earlier
self-nominators and all common retirements are omitted from the
residual reference. Pivot the original reciprocal batch.

## Preparing the next round

For the next cache take all surviving members of K that had two
active neighbours in K immediately before the pivots and no active
neighbour among the pivoting labels. By saturation retirement they
have no other surviving active neighbours. The lists stay exact
through the entire batch. Indeed, before a first change at such a
vertex there would have to be an active contact with a pivot endpoint,
and all those contacts were absent initially. This argument includes
the possibility of an edge to a previously unknown common label.

Only the following labels need be live next round.

* Remaining common labels, say a'.
* At most 2r unknown changed labels.
* At most 2r open certified labels.
* At most 2r further certified survivors touching a pivot. Each of
  the 2r pivot endpoints already uses one slot for its partner.

Thus m' ≤ a'+6r. The cache can be prepared from old lists and the
two refreshes. Only live labels need new comparisons to order their
lists. In particular a previously cached vertex that loses a neighbour
is returned to the live set before any stale comparison is used.

## Linear total comparisons

Let a count common labels at the start of the round. After initial
retirements there are p pairs and s unpaired labels across the two
orientations. Then

    2p+s ≤ a+2r,       s ≤ 2r,       a' ≤ p+s+4r.

The middle bound uses at most one singleton per open target. For the
last bound every pair leaves at most one member plus any retained
witness. Hence 2a' ≤ a+12r and 2m' ≤ m+24r. Each pivot removes one
change per shore permanently. With k the current number per shore,

    m + (2m' + 24(k−r)) ≤ 2m + 24k.

Summing gives O(n) total live volume, including the last round with
no changes. Each operation on prices costs expected O(m) per round.
This proves the claim even if every nonempty round has only one pivot.

## A dense example with long runs

Use two consecutive binary paths of length k per shore. In each
path take unit basis rows indexed from 1 and outsider columns
y_i = x_i + x_(i+1), omitting the second term at the end. Add all
first-path row entries to every second-path column. Within each
path put the columns first in increasing index, then rows in decreasing
index. Put the whole first path before the second.

All columns win by triangularity and the first path spans its rows
before the second starts. Every label changes. The k² additional
edges are inactive. Each path has precisely one reciprocal pivot at
its first index, leaving the same situation on the suffix. There
are k rounds on 4k labels, and only constantly many live labels per
round after the first.

## Checks

[ActivePivots.lean](../../LinearMatroid/ActivePivots.lean) verifies
the active rectangle from the fill implication, persistence of an
untouched list through a batch and the numerical boundary and volume
estimates. [PivotScreen.lean](../../LinearMatroid/PivotScreen.lean)
checks the projection rank argument. The nomination counting,
matroid interpretation and algorithm are written proofs.

[Binary differential tests](../../experiments/active_pivots.py)
reconstruct the complete active graph to check the lists, compare
each residual optimum to greedy and check live volume. The test uses
sorting as an oracle inside the projection. It is not a linear-time
implementation.
