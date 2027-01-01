# Searching for short certificates is a hypergraph problem

[Coloured thresholds](COLOUR_THRESHOLDS.md) detect all certificates of any fixed length in expected O(n log log(4+n)) comparisons.

[Pair thresholds](PAIR_PILOTS.md) take expected O(n log log(4+n)) comparisons for arbitrary graphs, giving the same bound for two-comparison certificate detection.

[Choosing the direction per target](../batches/CHOICE_SPAN.md) gives an exact
comparison bound using the smaller of two hidden legal lengths.

[Four released rows](../projections/PROJECTION_HOLES.md) suffice to encode arbitrary
pair thresholds, even on two bases with an easy ordinary optimum.

The [single-comparison filter](REDIRECT.md) uses set minima and maxima.
What if we allow k comparisons in a certificate, for fixed k ≥ 2?

**Threshold problem.** There are keys and targets with distinct hidden
weights. For each target x we know an arbitrary family of sets of at
most k keys. Report whether some member consists entirely of keys
cheaper than x. At k = 2 this asks whether a graph has an edge inside
a cheap prefix. The graph can differ for each target. Size means
the number of labels, regardless of how many sets are specified.

**Equivalence.** Finding every live label with an actual certificate
of length at most k is equivalent, up to linear comparisons and
linear instance size, to the threshold problem. The reverse reduction
already works on rank 2k+2 matroids after a transcript of disjoint
pair comparisons. Thus even the two-comparison case permits arbitrary
graphs. We do not know the unrestricted comparison complexity.

## From certificates to thresholds

For each live x list the sets U of at most k other labels for which
the known predecessors of x together with the downsets of U span x.
[Redirection](REDIRECT.md) proves that a cheap set exists exactly
when x has a loss certificate of length at most k. Repeat on the
reversed dual for wins. Targets can also be keys. If disjoint roles
are needed, use two consecutive copies of each label and simulate
comparisons by the original keys, putting the key copy after the
target copy. Empty sets can be answered directly. Smaller nonempty
sets can be padded to size k by shared extra keys known cheaper
than all original labels.

## From arbitrary thresholds to rank 2k+2

Use disjoint roles and k-element sets. Add inert labels to ensure
at least k+2 original labels. For each label a make a pair d_a < a.
The dummies may all be placed first in the actual order. Tell the
certificate algorithm **only the pair comparisons**. Give no other
order information, including about the padding. No extra weight
comparisons are needed to simulate queries.

Take r = 2k+2. Declare an r-set a hole if it consists of all the
pairs for a target x and the k keys of one of its specified sets.
Give S rank min(|S|,r), except that holes have rank r−1. This is
a sparse paving matroid. In detail, unit increments follow from the
sizes. A zero increment on adding a fresh label a below size r can
only occur at an (r−1)-set completing a hole. Any strict superset
still missing a has full rank since it contains the mate of a and
cannot be a hole. Zero increments at size at least r persist as
well. This proves diminishing returns.

Every real target is live. It can follow just its dummy, or appear
last when the remaining labels have full rank. For any redirected
loss certificate, the initial predecessor d_x and k downsets bring
at most 2k+1 labels before x. To span x one must reach that number
exactly and complete a hole with x. This requires k whole pairs.
A dummy alone supplies only one label, and every other real member
of the hole must be a nominated endpoint. Since each hole uses just
one target, its other real labels constitute exactly a specified
set for x. Conversely those k comparisons suffice if true.

To also exclude short win certificates, add enough extra inert pairs
to put the total number of pairs at least 2k+2. The reversed order
gives x no forced predecessors, and k redirected comparisons supply
at most 2k labels. Dual rank is full on this small set even after
adding x, since the complement still has at least r+1 labels. So x
cannot lose in the dual on this prefix. Equivalently x cannot have
a short win certificate. The reduction works even for a filter that
reports just the presence of a short certificate in either direction.

This distinction matters for the main conjecture. Exact optimisation
on the constructed instances takes linear comparisons for fixed k
by scanning for the next cheapest label up to r+1 times. A lower
bound for the filter would only rule out insisting on this extra
information.

## Two ways to avoid sorting

**Ordered targets.** If targets are already ordered, visit them
from dearest to cheapest. Keep all keys initially. While a surviving
set exists for the current target, take one and compare its members
to the target. On success report yes and advance. On failure discard
a failing key globally, as it fails every later threshold too.
Report no when no set remains. Every test advances a target or
deletes a key, for at most k times the number of labels in comparisons.
For several known target chains restart the algorithm on each chain,
charging only the keys appearing on that chain.

**Unordered targets with structured graphs.** At k = 2 ignore isolated
vertices, take the cheapest remaining vertex a, and test its cheapest
neighbour. If a is too dear, report no. If both are cheap, report yes.
Otherwise all neighbours of a are too dear. Remove them and repeat.
For m targets and n keys, two shared [set minima](../../THEORY.md#verification-and-sampling)
calls per round give expected O(n+m) comparisons. Singleton tests can
be handled separately in one batch.

A bound on the number of rounds is the largest d for any target
admitting vertices a₁,…,a_d and b₁,…,b_d such that

    a_i b_i is an edge,    a_i b_j is absent whenever i < j.

Choose b_i to be any surviving neighbour at step i. Every later
neighbour survived the earlier deletions. Thus the displayed pattern
is necessary, and also forces the adjacency matrix to have rank at
least d over every field by its triangular submatrix. Bounded rank
suffices. The pattern gives a sharper test, for example on a complete
graph it has length at most two even at unbounded rank.

[PairCert.lean](../../LinearMatroid/PairCert.lean) constructs the rank function
for arbitrary paired holes and proves the cover-size bound and hole
test used in the reduction. [scripts/check_pair_cert.py](../../scripts/check_pair_cert.py)
checks rank axioms and all sets of up to two additional true comparisons
on small instances. The algorithmic bounds are mathematical arguments.

## One list of representatives for every prefix

The graph algorithm extends to arbitrary set families. In fact, before
we even compare with the target, we can preserve the answer at **every**
threshold using a single short list. The bound below is independent of
the number and sizes of the sets.

For a target with family H, make columns indexed by sets T of keys.
The column for T is

    C(T) = {v outside T : T ∪ {v} belongs to H}.

Ignore empty columns. Write d for the maximum triangular length over
the targets. For one target this is the greatest number of keys
v₁,…,v_d with columns C₁,…,C_d such that v_i belongs to C_i but no
earlier v_j belongs to C_i. The entire parameter is computable
from unweighted data. It is bounded by the rank of any matrix
with these nonzero positions over any field, by the triangular minor.

**Algorithm.** For each target independently, take the cheapest key
in the union of the remaining columns, append it to that target's
list and discard every column containing it. Stop when none remain.
In each round use one shared set minima call over all unfinished
targets. The union, even of exponentially many columns, is just one
unweighted set of keys per target.

Each chosen key has a still-uncovered column witnessing its place
in a triangular sequence. There are at most d rounds. More precisely
the list consists of exactly the distinct column minima in increasing
order, since a column is removed when its minimum is found. And the
largest attainable number of distinct minima is exactly the triangular
length. Put any witnessing sequence first in the given order to
realise its minima. This is the same [separation test](../projections/PROJECTION_WIDTH.md)
as for the union of projected greedy answers.

**Replacement proof.** Start with any member A of H and any v in A
outside the list. The column for A − v contains v. Its minimum is
on the list, strictly cheaper than v and outside A − v. Replacing v
by that minimum preserves membership in H. Repeat until the whole
set lies on the list. No replacement increases any order statistic.
In particular every cheap prefix containing an edge still contains
an edge after restriction to representatives. Columns for subsequent
steps can change, which is why the construction covers all columns.

Given the ordered list, find its first prefix containing any member
of H by free structural work. Its final key is the minimum possible
maximum of a member of H. One comparison with the target now suffices.
Handle an empty member or empty family separately. With n keys and
m targets the cost is O((n+m)(1+d)) expected comparisons on every
input by [set minima](../../THEORY.md#verification-and-sampling). Thus
bounded triangular length gives an expected linear filter, including
for higher certificate sizes. An unbounded matching already has
unbounded triangular length, so the general pair case is still open.

[EdgeMin.lean](../../LinearMatroid/EdgeMin.lean) proves triangular growth,
preservation of the minimum of each covered column and replacement
inside any downward-closed cheap set. [scripts/check_edge_min.py](../../scripts/check_edge_min.py)
checks the distinct minima and every threshold on random families.
