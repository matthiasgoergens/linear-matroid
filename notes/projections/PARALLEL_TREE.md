# A graphic model from an unordered basis

[Representatives inside dense flats](CLASS_SCALE.md) guesses a merge-tree colour to replace a winning outsider without finding the cheapest label.

[Selection after two-row rejections](CLASS_SELECTION.md) permits
changing parallel classes subject to a common rank cap.

Let A be any basis, B the remaining labels, r = |A| and n = r + |B|.
We minimise with strict priorities. Imagine contracting prefixes P
of A in increasing price, **ignoring B in this scan**. Keep the
matroid on B, writing loops as members of a distinguished root class.
The other classes consist of parallel nonloops.

**Theorem.** In expected O(n) comparisons, all between members of A,
we can recognise whether at every prefix these classes are independent
after taking one representative per nonroot class. Equivalently all
circuits on B at every cut have size at most two. On success we build
a graph on the same edge labels satisfying

    graphic rank(P ∪ Y) = matroid rank(P ∪ Y)

for **every** prefix P of A and **every** subset Y of B. Thus one
ordinary minimum spanning forest solves the problem in expected
linear comparisons. The graph works for any new priorities of B,
and for arbitrary deletions and contractions in B, so long as the
order within A stays fixed. Solving a new graph query may use further
comparisons. The algorithm never sorts A.

This [batch insertion](../boundaries/CIRCUIT_BIRTH.md) result allows arbitrarily
large, changing parallel classes. In particular it applies to a
restriction already solved with optimum A when A spans the incoming
batch B. Discard the old losers, since cheaper old winners already
span them. The result differs from [two-copy nomination](PREFIX_ROWS.md).
It needs only one orientation, but tests prefixes of A alone.
Cheaper B labels in the full order could conceal a large circuit
at an A-only cut.

**Even on failure**, let s count the dates in A when the class
partition changes. With one graphic forest call we can certify
at least s distinct losers, leaving an ordinary restriction on at
most n−s labels. For two disjoint bases of size r this gives a
problem of corank at most r−s, regardless of how large the prefix
circuits were. For instance [repair](../repair/REPAIR_FRONTIER.md) with
[the general bound](../general/FLOOD.md) and a prediction of all survivors
gives expected O(n + (r−s)L log₂(2L)) comparisons with
L = H log₂²(2H), H = 1 + log* n. All unweighted work is free.

## The tree of dates

Use vertices B plus a root *. Store a tree whose edges are either
initial or labelled by a member of A, possibly with repetitions.
For each P the components of the initial edges and the edges dated
in P must be exactly the classes above. In particular strictly
positive dates appearing in the tree are precisely the partition
changes. A date can merge more than two classes.

For b in B let S(b) be its fundamental support on A. If empty,
join b to * initially. Otherwise find its most expensive member w.
This is the date b becomes a loop. Get all such dates by one
[set maxima batch](../../THEORY.md#verification-and-sampling).
Group rows by common w. Connect one member of each group to * at w.
Two rows with different dates cannot become parallel nonloops,
since parallel nonloops become loops together.

Within a group, use a table with rows b and columns x in A.
At w all symbols are the same. For x different from w, give two
rows b,c the same symbol exactly when

    rank((A − {w,x}) ∪ {b,c}) < r.

These really are equivalence classes. After contracting A − {w,x}
the rows of the group are nonloops, since each can replace w.
The test is parallelism in that rank-two contraction. It works over
arbitrary matroids.

**Why the last difference is the date.** Fix b,c in the group.
For a prefix before w they are both nonloops. They are parallel
exactly when c is spanned by P plus b. In the basis A − w + b the
support of c contains b, since c can replace w too. Its other
members are precisely the columns where b and c differ, by the
displayed rank test. They all precede w since c is spanned by
b and the earlier columns, by exchanging w using b. Hence b and c
become parallel at their most expensive difference, or are initially
parallel if identical.

Run [the splitting table algorithm](TABLE_ROUTE.md) with priorities
reversed. Use one table for all groups with an artificial first
group identifier, discarding its edges. Collapse identical rows
first, joining the duplicates by initial edges. The path property
gives a tree within each group where the latest date on every path
is the last difference of its ends. Indeed two members of one group
never have the identifier as their first difference, so their path
stays inside the group. Together with the root edges this proves
the required component property and the linear expected cost.

## Recognising the exact case

Let c(P) count nonroot classes and let t(P) = rank(P ∪ B) − |P|.
Always c ≥ t. Both end at zero. The rank t drops by at most one
per arrival. If a class merge occurs at x, t drops by one, since
x is spanned by P and the rows involved. For a new loop this
follows by exchange. For a new parallel pair those two rows were
independent and become dependent.

Because this is a tree, the drop in c is exactly the multiplicity
of x. Therefore **all noninitial edge labels are distinct iff
c = t throughout**. In one direction the drops of t cannot exceed
one. In the other direction c−t is nondecreasing and ends at zero.
This also detects any initial excess without a separate test.

Contract initial edges of the tree. Give each b its own edge from
its vertex to *, allowing loops and parallel edges. For every
unused x of A add a bridge to a fresh leaf. On success, the A
edges form a forest. Contracting P in the graph leaves each Y ⊆ B
with rank equal to the number of nonroot classes it meets, exactly
as in the matroid. Adding |P| proves the rank identity. Every
interleaving is handled because greedy tests only such sets.
Contracting a fixed subset of B simply subtracts its common rank
from the corresponding ranks with that subset included.

## A safe filter when dates repeat

Instead keep the original vertices, discard initial edges and
retain just one tree edge for each distinct date. Add every star
edge b as above. The graph has a spanning tree made of its stars.
Compute its minimum spanning tree, containing |B| labels. Add back
all r−s unrepresented A labels to the candidate set.

To check safety, say b is grounded at a cut if spanned by all
cheaper labels in the actual order. The root is always grounded.
When a dated edge x joins b,c, they become parallel over the
A prefix through x. On every superset of that prefix the two
ground statuses agree. Also x is spanned by the strictly earlier
A prefix and b,c. For an edge to the root the analogous statements
are exactly the loop test and exchange. Thus each strictly cheaper
graph edge transmits grounding in either direction, including stars.

Every rejected edge has a cheaper path between its endpoints.
For a star the path meets the root. For a retained tree edge it
must also meet the root because the nonroot edges form a forest.
Both endpoints are grounded, so the rejected label really loses.
This certifies s rejections. No reasoning about paths of tied
copies of a date is needed.

For example take r ≥ 3 binary coordinate rows B and let A in order
be their sum, then copies of the first r−1 coordinates. The initial
sum creates an r-circuit, so [row erasure](ROW_ERASURE.md) at width
two would require at least r−2 rows on this chain. Yet every later
arrival grounds at least its own row, so s = r−1. Only one excess
candidate survives and a single circuit maximum finishes the solve.

## Checks and limits

[Prototype](../../scripts/parallel_tree.py) and [checker](../../scripts/check_parallel_tree.py)
use the table and graphic prototypes, with scans in place of shared
extrema. Tests compare every prefix partition to the rank oracle,
the date set to singleton and pair births, recognition to the
class-rank test, and the candidate set to full greedy. They cover
6,144 rank-three binary cases, 1,000 Vámos cases and 300 larger
binary cases. They do not measure the theoretical cost.

[Lean](../../LinearMatroid/ParallelTree.lean) checks the loop and pair
edge implications, the date comparison given the support test and
the class-count argument. [PredecessorForest.lean](../../LinearMatroid/PredecessorForest.lean)
checks propagation and rejection. Building the table, forest
composition and the total comparison analysis are written proofs.

Balanced uniform matroids with the two halves as supplied bases
have just two distinct dates for r ≥ 2, when the remaining rank
reaches one and zero. The filter alone gives no general constant
fraction. [Uniform blocks](PREFIX_BLOCKS.md) handle this example
by a different test.
