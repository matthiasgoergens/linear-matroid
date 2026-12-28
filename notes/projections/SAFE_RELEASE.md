# Deleting labels without changing the remaining prefix spans

Choose a basis B of r reference rows. Some labels X are marked for
deletion. We want to contract as few rows as possible so deleting X
will preserve **every** greedy prefix span in the contraction. Marks
can include rows. We minimise in a strict order and charge only
weight comparisons.

Write F(D) for the free winners when B − D is contracted, retaining
every other label. A release D is safe if F(D) avoids X. This is
exactly the prefix requirement. In the scan with B − D contracted
each marked label must be spanned on arrival. Removing all these
labels together then preserves the span by induction. Conversely,
if a marked label raises rank the prefix ending there changes.
So an answer on a safe release can be computed on the retained
sample, and **all its winners are globally correct**.

[Width two](RELEASE_FOLD.md) means each winner can be spanned by
the cheaper labels and at most two reference rows. The promise is
only along the actual order. There is no dual promise.

**Results.**

* At width two, every inclusion-maximal safe release has maximum
  size and returns the same winners. They are the union of the
  answers over **all** safe releases.
* With independent marks of fixed probability q > 0, we can find
  this optimum release and its answer in expected
  O(n (1 + log₂ log₂(2+H))) comparisons, H = 1 + log* n.
  This uses no supplied optimum. It computes a partial answer.
  Each fixed order gets the guarantee, with expectation over
  the marks and algorithm. Given the original optimum as an unordered
  set, arbitrary marks take expected O(r) additional comparisons
  after reading them for free.
* For arbitrary matroids we bound the loss of any maximal choice
  by a matching of crossing release witnesses. The number of rows
  contracted is at most the sum of the [prefix prices](PREFIX_ROWS.md)
  of marked winners.

## The general release system

F is increasing by diminishing returns and |F(D)| = |D|. Call an
inclusion-minimal release for a winner x a term of x. Thus x is
returned exactly when some term is contained in the release. A
release is safe iff it contains no term of any marked winner.

Let D be maximal safe. For each i outside D, F(D+i) adds a unique
marked yᵢ. The set B − D spans yᵢ over its cheaper prefix in
the original matroid and removing any of these i destroys that
span. Take a minimal explanation inside B − D. It contains all
those i. Thus with G = F(B) and dᵧ the largest explanation size,

    |G ∩ X| ≤ |B − D| ≤ Σ_{y in G ∩ X} dᵧ.

The lower bound follows from |F(D)|=|D| and F(D) ⊆ G − X.

### Matching the losses

Let U be the union over all safe answers. For each x in U − F(D)
choose a term Cₓ contained in a safe release. For each i outside D
choose a term Aᵢ of yᵢ contained in D+i. Necessarily Aᵢ − D = {i},
so these terms are distinct even when the labels repeat.

**There is a matching of all missed x to distinct i in Cₓ − D.**
For any subfamily release D together with the union of its Cₓ.
All those new x appear, so the number of additional rows is at
least the size of the subfamily. Apply Hall's theorem.

Every matched Cₓ and Aᵢ cross. They meet at i. Aᵢ cannot lie in
Cₓ by safety. Cₓ cannot lie in Aᵢ since D+i has only one new
winner and it is marked. In particular a cover of the crossing
graph between safe terms and marked terms bounds the number of
misses. The graph uses terms as vertices, counting each set once
on each side. The chosen Cₓ could coincide for different x only
if the same release were minimal for two outputs. Deleting any one
of its rows would then remove both, impossible.

When there are no such crossings all maximal answers equal U.
At width two the [parallel classes](RELEASE_WITNESS.md) only merge
or become loops. Each merging winner has the two child classes
as terms and each grounding winner has its last class as its sole
term. These sets form a laminar forest. In fact the minimal forbidden
sets are disjoint, so safe releases are a partition matroid, allowing
at most |C|−1 rows of each minimal forbidden set C. Nonparticipating
rows are free. One contracted row per minimal forbidden set suffices.

Width three can fail. In binary coordinates take three rows and
present 111, 100, 010 before the reference units. Mark only 100.
Every singleton returns 111. Releasing the first coordinate alone
is maximal safe, but the other two together return 111 and 010.

## An algorithm without the optimum

Initially D is empty. Some rows will be permanently frozen, the
others outside D are live. For every live i find the new winner of
D+i. This is one [nomination batch](RELEASE_OVERLAP.md) using the
known basis F(D) ∪ (B − D). The row itself competes. It costs
expected O(n) comparisons for all live i.

1. Permanently freeze rows returning marked labels.
2. For every distinct unmarked reply release one of the rows giving
   it. Add all these replies to F(D). Leave other rows live.

Monotonicity and counting justify the simultaneous update. Frozen
rows can never be released safely in an extension. The procedure
terminates with a maximal safe release, on every matroid. At any
intermediate stage, contract F(D) and all permanently frozen rows.
The live rows are a basis. Its release map agrees with the original
on extensions by live rows, removing F(D) from the answer. This
is [the composition identity](RELEASE_FOLD.md). Width cannot increase.

### Rapid decay under random marks

At width two draw the hidden forest on reference leaves. A merge
joins two subtrees and a grounding finishes a tree. The clusters
just before these events are exactly the terms. Call a subtree
clean when all its **internal merges** are unmarked. Its outgoing
event need not be clean.

After k rounds every live row represents a clean subtree on at
least 2^k leaves containing just that one live row, all its other
leaves released. The subtrees are disjoint. Initially take leaves.
A surviving row i had the same unmarked reply as another row j that
was just released. As each answer has at most two terms, these
must be the two children of that merge, one with only i unreleased
and one with only j unreleased. Each contains its old representative
subtree. Indeed if the child were strictly inside the old subtree
it could still be the triggering term, but that would make the old
subtree contain the sibling as well, hence the other live row.
Every internal merge of either child has a child of its own fully
released before this round, so already won unmarked. This proves
the induction.

Fix the forest before drawing any marks. In each surviving subtree
find a minimal descendant with at least 2^k leaves. The list of all
such minimal nodes is fixed, disjoint and has size at most r/2^k.
A node with s leaves needs s−1 distinct unmarked merges. Thus for
mₖ live rows, without conditioning on the adaptive history,

    E mₖ ≤ floor(r/2^k) (1−q)^(2^k−1).                         (1)

The bound is sharp for forests of complete balanced trees on 2^k
leaves, with one final grounding per tree. A clean tree retains one
row and a dirty tree cannot retain any at this depth.

## Finishing without sorting

First consider a width-two instance with **known** optimum G.
Discard losers. They cannot win any release. Keep a parallel
reference copy of each row as a coordinate, separate from the
candidate labels. Apply the [parallel tree](PARALLEL_TREE.md)
to G as the old basis and the reference copies as incoming labels.
This costs expected O(r) comparisons. Prefixes of G span precisely
the original prefix flats. The resulting tree on rows and a root
has one edge per winner, with cheaper-edge components exactly the
prefix classes, the root component grounded.

Keep unmarked edges. Replace each marked edge by two edges from its
ends to the root, with its old priority and arbitrary mutual order.
Ignore loops. Obtain a minimum spanning tree using the
[repeated-key algorithm](../graphic/LABEL_FILTER.md). Contract the reference
row at the nonroot end of each selected replacement edge.

To verify this, consider Kruskal in thought. After each date the
components are the old components with every component touched by
a previous or current marked edge joined to the root. Just before
a marked edge, its nonroot child classes are its terms. A replacement
is selected precisely for a child with no earlier mark inside, which
is exactly a minimal forbidden term. Hence we select one row in
each required block. An unmarked edge is accepted precisely when
one of its terms contains no earlier marked term. Equivalently it
has a safe term and belongs to U. Thus the same tree returns both
the optimal contractions and the free winners. This calculation
uses only G and the comparisons among its labels.

For an unknown optimum, stop nominations after k rounds. In the
remaining rank-mₖ contraction find its full optimum by
[empty prediction and repair](../repair/REPAIR_FRONTIER.md) at expected
cost O(n + mₖ P), where P = H log₂³(2H) by [FLOOD](../general/FLOOD.md).
Then run the known-optimum algorithm above on that contraction.
A maximal safe extension there is globally maximal. Choose k least
with 2^k ≥ 1 + ln(P)/q for 0 < q ≤ 1. By (1) the expected terminal
cost is O(n), proving the bound. For arbitrary marks omit the
probability factor and use 2^k ≥ P instead. The width test on the
terminal tree can be checked. If it fails, continue nominations to
maximality, with no general maximum-size guarantee.

This gives an exact way to choose a large minor on which randomly
deleting candidates is harmless. It leaves the winners behind the
frozen rows unresolved in the original problem. In particular the
doubly exponential decay in (1) counts live rows in the **safe
release problem**, not all the remaining decisions of the original
optimisation.

## Checks

[Lean](../../LinearMatroid/SafeRelease.lean) proves the prefix span
induction and completeness of maximal answers under the no-crossing
test. The matching, forest and runtime arguments are written proofs.
Run `python3 -B scripts/check_safe_release.py` for 14,212 masks on small
binary examples. It checks maximality, the price bound, matching
conditions, width-two completeness, the marked tree rule and the
mean live count at each round. The checker enumerates releases and
simulates the forest using known terms. It does not measure costs.
