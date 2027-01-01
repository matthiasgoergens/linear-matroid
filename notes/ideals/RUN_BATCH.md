# Batch local comparisons and recurse on fewer prices

[Public networks](RUN_NETWORK.md) supply the same test for shared unions of quota sets and for hidden routes in a fixed graph.

[Grouping long runs by length band](RUN_BANDS.md) improves the log* n term in (1) below.

Suppose upper quotas on subsets describe the independent sets of a
matroid on n ≥ 1 labels. Use public ties. All bounds are expected
weight comparisons for an always correct algorithm on every order.
Unweighted computation can be exponential.

* If R is the sum of column run counts in any row order, exact
  minimum basis selection costs

      O(n log₂(2 + R/n + log* n)).                              (1)

  This is O(n log₂(2+log* n)) for bounded average runs. In contrast
  to the [moment bound](RUN_PACKING.md), no higher moment is needed.
* Put the rows anywhere on a rooted tree of fixed depth h, allowing
  auxiliary sets. Let W be the sum of symmetric differences on its
  edges, including an initial step from empty. Then the cost is

      O_h(n log₂(2 + W/n)).                                     (2)

  In particular **linear total changes suffice at fixed depth**.
  Individual labels can occur arbitrarily often. A star gives the
  total incidence version. The tree need have no containment
  properties. Even auxiliary sets need no quota.

The same conclusions hold for dual presentations by reversal. The
fixed-depth result concerns presentations defining the matroid,
a different hypothesis from a [prefix promise](../heaps/SPARSE_QUOTAS.md).
For (1), traversing a tree in depth-first order also gives R ≤ W
without any depth bound. The remaining gap is the log* term inside
the logarithm. It arises only in grouping runs into small lists.

## A general test with a public graph

At a recursive call there are v live labels on m distinct comparison
keys, 1 ≤ m ≤ v, with a public tie order within each key. Set x=v/m.
Retain an original size ceiling n. Let K ≥ 2 be fixed at the root.
The following condition suffices for O(n log₂ K) comparisons. It
must hold on every minor and every strict order refining any such
key assignment. The graph is chosen **before** seeing that order.

Set s = 1/65536, ε = s²/2. Above a fixed cutoff of at least 512 put l = floor(m/512).
Choose a public graph on the labels with at most

    v · poly(K n/v, x)

edges. For the actual greedy basis G direct every feasible exchange
b → y from winner to loser. In hindsight ignore ≤ εv/2 losers.
Partition the rest of the losers into at most εl/2 cliques of the
public graph. Require that for each exchange b → y whose endpoints
are not adjacent in the public graph, b precedes **every** member
of y's clique, whenever y is not ignored. The partition and G are
only used in the proof. One can search for graphs exhaustively.
For bounded m just sort the keys.

**Compress.** Compare every public edge, then sample l labels uniformly
without replacement. Give each label the largest sampled predecessor
in the transitive closure, including itself when sampled, using
bottom if absent. Use these as proxy keys, breaking ties by a
topological order of the known comparisons. Equal original keys
are ordered publicly. The proxy respects every public comparison
by nesting of predecessor sets. A nonadjacent exchange is protected
too if y's clique has a sampled label z at or before y. Indeed

    proxy(b) ≤ b < z ≤ proxy(y)

in the actual strict label order, with bottom first. The expected
number before the first sample in a fixed clique is at most
(v+1)/(l+1) ≤ v/l, counting the entire clique if unsampled.
For instance sum the probabilities of missing each initial segment,
or use symmetry of gaps between sampled positions in the fixed
label order rearranged to put clique members first. Hence the
[feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
bounds expected missed winners by εv. The cliques are fixed before
the sample. The argument needs no menu of possible partitions.

**Solve and repair.** Solve the proxy exactly by the same algorithm
on v labels and at most l+1 ≤ m/256 keys. Proxy IDs are known,
and comparisons of these IDs reduce to original key comparisons
or public ties. Apply [square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
to its answer with both rates s, recursing on the four repair
problems with the original keys of this call. Expected total repair
volume conditional on the call is at most

    [2s + (2/s−2)·2ε]v ≤ v/16384.

All local work costs expected O(m log₂(2 + K n/v + x)).
Indeed pairs are two-element [set maxima](../../THEORY.md#verification-and-sampling).
One batch with q requests costs O(m log₂(2+q/m)) expected comparisons,
even for overlapping sets. Select the appropriate public representative
per key within a set. Propagation needs at most v maxima. Each of
the constantly many repair filters uses at most v circuit extrema
and v pair tests, batched separately. The public comparison graph
can be frozen, ignoring all incidental comparisons in these routines.

With n fixed charge a node

    Φ(v,m) = n^(1/2) v^(1/4) m^(1/4).

This pays for local work up to a factor O(log₂ K), since Φ/m =
(n/v)^(1/2) x^(3/4). The proxy costs at most Φ/4. A repair child
of volume zv has potential ratio r with r⁴ ≤ z because its key
count cannot increase. Thus 64r ≤ 3+65536z by applying
4t ≤ 3+t⁴ at t=16r. The four children together cost in expectation
at most (12+4)Φ/64. Total expected child potential is at most Φ/2.
Empty calls are free. As in [recursive rival discovery](../rivals/RIVAL_RECURSION.md#close-the-recursion),
define the analysis tree with the mathematical answers to recursive
requests. Fresh coins give geometric expected potential, so this
tree is finite almost surely. Induction then gives exactness. At
the root Φ=n.

## Shared prices for groups of rows

The following supplies the test graph. In a minor retain the original
rows with capacities reduced by occupancy of a basis of the contracted
set and remove all nonlive columns. Replace capacities by actual
minor ranks. This preserves the independent sets.

Group rows, and in each group let I be their intersection, J their
union and J−I their boundary. Request all pairs in each boundary.
The [interval exchange lemma](INTERVAL_PRICES.md#an-exchange-lemma-for-an-arbitrary-matroid)
now applies because we know the full boundary order. Recall the
construction in hindsight.

* For each group with some tight row use as price the last global
  winner in J outside the local basis of (M restricted to J)/I,
  or bottom if none. Other groups get infinity. Break price ties
  by group ID.
* Each loser has a witnessing tight row with all its winners cheaper,
  by taking a quota violated by its fundamental circuit. If the
  loser lies on that group's boundary assign it there. Otherwise
  assign it to the least-price group whose intersection contains it.
* Each assigned loser is above the group's price. Every exchange
  into it from above that price is internal to the boundary and
  already compared. Hence assigned losers can be subdivided into
  arbitrary cliques within each group for the public graph test.

The boundary assignments cost at most one clique per group. We
still need cliques for intersection assignments.

## Ordered rows

Take K = 2 + R/n + log* n. At a call the total number of runs is
at most R. Put Q = 2 + K n/v + x. Below, sufficiently large absolute
polynomial sizes are allowed. If m is below any required absolute
constant we can sort instead.

Group consecutive rows greedily while internal symmetric differences
sum to at most B = ⌈C Q⁴⌉. There are f ≤ 1 + 2R/B groups by charging
the outgoing edge of each finished group too. Boundary sizes total
at most 2R and each is at most B. Thus the pair budget holds.
Each run in the group intersections requires a separate original
run, so there are at most R intersection runs.

Use the [four public lists per run](RUN_PRICES.md#four-public-lists-per-run)
on the intersections with chunk size B. Request all pairs inside
all chunks, costing O(BR) requests. For any group priorities the
intersection assignments split into cliques indexed by owner and
chunk, numbering at most

    O(f + (R+f)(1 + log₂ B + log* (R+f+2))/B).

Since R ≤ vQ, log* (R+f+2) = O(Q) and x ≤ Q, this plus the
boundary count is at most εl/2 by making C and the constant sorting
cutoff large enough. Indeed the nonconstant terms are
O(v(1+log C)/(C Q²)) and l ≥ m/1024. This proves (1).
No label is ignored.

## Fixed-depth tree

Here K = 2 + W/n and Q = 2 + K n/v + x. Add an empty root if
necessary, adjusting h by one. At each call restrict all sets to
live labels. Total edge length is at most W. Choose a threshold
B polynomial in Q, specified below.

Group the rows into f = O(1 + W/B) groups, each spanned by a
subtree of length at most 2B and with the subtrees edge-disjoint.
Cut edges longer than B first. In each remaining component work
bottom up. Pass a connected remainder of length less than B up
from each child. With its attaching edge this is at most 2B.
Finish pieces already of length at least B separately, then collect
the smaller branches at the parent until reaching B and finish
that group. Repeat. Assign rows at a junction to just one piece,
passing the junction row in the remainder if convenient. Charge
one final remainder per component and discard empty groups.
Boundaries therefore total at most W with each at most 2B.

Build a tree for just the f intersections. Attach each intersection
as a leaf at the highest vertex of its spanning subtree. This costs
at most that subtree's length in edits. Keep only paths to these
leaves. The tree has depth H ≤ h+1, at most Hf edges and at most
2W changes. Set D = ⌈4Q/ε⌉. Ignore labels with more than D changes
on this tree. There are at most 2W/D ≤ εv/2 of them.

At each edge list the labels entering there (absent at the parent,
present at the child). Break each list into public chunks of B and
compare all pairs within chunks. This costs O(WB) requests.
Assign each nonignored intersection target to its last entering
edge on the path to its owner and to its chunk there.

**Few owners per entering edge.** Order the children of each vertex
by the earliest priority of a leaf below that child. On a target's
path after entry, every earlier sibling at a branch contains a leaf
of higher priority than the owner. That leaf lacks the target,
otherwise it would have won. Since the target is present at the
branch, the sibling subtree including its attaching edge contains
a deletion of that label. Different siblings charge distinct edits.
Thus at every step the chosen child is among the first D+1.
There are at most (D+1)^H possible owners below a given entry,
padding shorter paths or using the leaf bound for a bounded-branching
tree. This reasoning is only for counting. The learner does not
know the priorities.

Consequently including boundary targets the number of cliques is at
most

    f + (D+1)^H (Hf + 2W/B).

The additive 1 in f needs care for very few groups. If W < B, put
all rows in one group and compare its entire boundary. The intersection
is empty when we include the empty root as a redundant row in that
group. This also works when W = 0. Otherwise f = O(W/B), so choosing
B = ⌈C_H Q^(H+4)⌉ for sufficiently large C_H gives at most εl/2
cliques. This proves (2).

## Checks and open question

[Lean](../../LinearMatroid/RunBatch.lean) checks proxy protection,
the skipped-sibling count given distinct charges, and the numerical
repair and potential inequalities. The graph construction, sampling
and recursion are written proofs. The [checker](../../scripts/check_run_batch.py)
tests the pathwise proxy error on all four-label matroids with circuit
rows in every row order and consecutive grouping, and on a twelve-label
example with split intersections. All 658,752 sample tests passed.
They do not test the asymptotic chunk bound.

For arbitrary row orders it would suffice to replace the log* term
in the four-list estimate by a polynomial in log B. More generally
we need only a public graph of v · poly(2+R/v,x) edges allowing
O(m) cliques with an arbitrarily small constant and a small exceptional
fraction. Can it be built without restricting the tree depth?
