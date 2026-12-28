# Sorting selected neighbourhoods to find short proofs

**Update.** [Combining thresholds](BAND_SWEEP.md) removes the
iterated-log overhead below. Bounded paths now cost linear comparisons.

**Theorem.** In [pooled certificate search](CHAIN_CLAIMS.md) let the
opposite claims conflict through any fixed list of O(n) known
inequalities, allowing equal endpoints as well. A single shared list
serves all targets. No minor exclusion is required. For fixed proof
length d and m ≤ n targets, expected O(n) comparisons suffice to

* answer every target if each has some satisfied claim, or
* without that promise, make at most h + εn mistakes for any fixed
  ε > 0, where h targets have no satisfied claim.

Each bound is for every input. Randomisation is only used for the
preparation. After it the search is deterministic. More generally
the list graph G can have

    L = ∑_v log₂(1+deg_G(v))

arbitrarily large, at expected cost O(n+L). This covers dense pieces
occupying a small part of the ground set. We can also **learn the
directions** of the list from scratch within the same bound, if
only its undirected pairs are given.

For any matroid use the [redirected stars](REDIRECT.md) as claims.
Other known comparisons can be used freely to define these stars.
The condition is that for each loss T and win U there be y in T
and z in U with z = y or z < y on the shared list. We may choose
which claims to include, paying a blank only when none holds. If a
linear list and bounded claims with at most n/32 expected blanks
can be prepared in expected linear comparisons on each minor, ε = 1/96
and [shared-sample repair](../repair/SQUARE_REPAIR.md) give the main conjecture.

**Scope.** A path witnessing z < y is not automatically a listed pair.
The [minor-exclusion result](REACH_CLAIMS.md) handles arbitrary paths
in restricted graphs. Below we give a separate bound for short paths
in unrestricted sparse graphs.

## One shared preparation

Use undirected degrees D(v) in G. At each v sort just the neighbours
u with D(u) ≥ D(v). Ties can be included at both ends. The lists may
be extremely long. Query the union F of all pairs within these lists.

A label u occurs in at most D(u) lists, each of length at most D(u).
Hence its degree in F is at most D(u)². An acyclic orientation of a
graph is determined by its indegrees, since the edges on which two
such orientations differ would otherwise have balanced indegrees and
outdegrees and contain a directed cycle. Thus the log of the number
of possible reports for F is at most

    ∑_u log₂(1+D(u)²) ≤ 2L.

Use [graph learning](../entropy/STAR_ENTROPY.md) with the uniform menu of acyclic
orientations. This proves the claimed cost, including if G was chosen
adaptively before this step. The same reasoning applies to G itself.
Sorting each list in isolation would not give this estimate, even on
a regular graph of growing degree.

## How to use the sorted lists

As in [reachability search](REACH_CLAIMS.md#applying-the-lemma), fix
a loss trial at target x. Pick a record from the loss pool according
to its weight, then a uniform endpoint y of its nonempty loss claim.
Write μ for this distribution. For **every** opposite claim U at least
one z in U has μ-mass at least 1/d² on the y with listed z < y or z = y.
Indeed each record contributes at least 1/d to the union over U.
We only use endpoints other than x.

Split those pairs into two relations. In the first D(z) ≤ D(y), in
the second D(z) > D(y). Put the equality z = y in the first relation,
inserting z itself at the start of its sorted list of dearer neighbours.
Set α = 1/(2d²). It suffices to cover every z having at least α mass
on its row in either relation. To cover z, supply a test label v
known to satisfy z ≤ v and v ≤ y for a set of y of mass at least α/2.

**First relation — sorted rows.** For each heavy row take its weighted
median v. The lower half through v has mass at least α/2 and the upper
half from v does too. Pick a maximal collection of pairwise disjoint
lower halves. There are at most 2/α. Use the medians of these rows as
tests. Any heavy row shares a lower-half label y with a chosen row,
so its z is at most y, which is at most the chosen median. That
median covers the required mass on its own row. Atoms cause no
problem because both halves include the median.

**Second relation — sorted columns.** Take the maximal heavy z in the
known partial order, using all of them as tests. Two distinct maximal
ones cannot share a y, since that column is sorted. Thus there are at
most 1/α of them. Every heavy z is below one of these maxima.

Compare x against the at most 3/α nominees. If all are cheaper, each
opposite claim has a cheaper endpoint and cannot hold. If v is dearer,
the records requiring some endpoint at or above v have weight at least
α/2 of the pool and are impossible. Delete them and retry. For a win
trial reverse the weights and use the same preparation. The
[record count and weighted skip argument](CHAIN_CLAIMS.md#dropping-the-promise)
apply with deletion fraction α/2 within the pool. This proves the
theorem. In particular the same few comparisons per trial suffice
for **any** adaptively chosen endpoint distribution.

## Paths of length at most r

Now take any graph of O(n) known comparisons. Permit a directed path
of at most r edges as the conflict for each pair of claims, with r ≥ 1.
For fixed d and ε, the following bound suffices for the same guarantees:

    O(n [r + (1+log* n)³]).

Here log* counts iterated binary logarithms to reach at most one.
In particular paths of fixed length need only a polynomial in log* n
overhead. A constant number of the degree bands below gives linear
comparisons for fixed r.

Classify each chosen witnessing path by its largest original degree.
Use a first band [0,16) followed by bands [a,2^a) starting at a = 16
and continuing at the previous upper endpoint. Stop after the maximum
degree. Let b count the bands. In one band [a,A), call its vertices
hubs. Use distances in the undirected graph induced by vertices
of degree below A. Learn the comparisons between all pairs of hubs at
distance at most 4r. The comparison graph on these hubs has maximum
degree at most (1+A)^(4r), by counting walks with waiting steps.
The same indegree argument gives O(r log(1+A)) expected comparisons
per hub. In each band this is O(r(1+D(v))) per hub v. Each vertex is
a hub once, giving O(rn) in total.

At a trial use α = 1/(bd²). For each band take as rows the sets
of endpoints y witnessed from z by paths in that band. A heavy z
has mass at least α in its row. On each such path designate some
hub of maximum degree. All designated hubs for a fixed z in this
band are sorted since their distances via z are at most 2r. Take
the cheapest designated hub u(z). Then

    z ≤ u(z) ≤ y  for every y on this row.

If two rows share y, their u values are comparable. Indeed the walk
from u(z) back to z, on to y, back to the other row's source and
then to its u has length at most 4r. It stays below the degree ceiling.
Use the distinct maximal u values of heavy rows. As in the sorted
column argument there are at most 1/α in this band. They cover
every heavy row, and a failed comparison eliminates at least α of
the pool. The same estimates hold in reverse. A path of length zero
uses its sole vertex as hub.

There are O(b/α) tests per trial and O(n/α) trials by the same record
bound, including with weighted skips. This gives O(nb³) after the
preparation. The paths and claims may be chosen after the preparation.
As throughout, claims exclude the target and we use paths avoiding
the target, automatic for incomparable endpoints.

## Dense conflicts described by intervals

There is a different linear preparation if, in one known auxiliary
ordering of the labels, every row of the relation z ≤ y is a union
of at most c intervals. Here c is fixed, the rows need only list the
pairs used for conflicts, and the auxiliary order need have nothing
to do with the weights. **There is no interval condition on columns.**

In O(n) deterministic comparisons construct the min Cartesian
tree of the auxiliary sequence. A monotone stack suffices. On each
insertion pop until the top beats the new label, put the popped subtree
under the new label and attach it on the right spine. Each label can
be pushed and popped once. Inorder is the auxiliary order, and heap
order proves that the lowest common ancestor of the two ends of any
interval supplies its extremum. Henceforth we know these extrema for
all intervals.

Use α = 1/d². The following partitions are free to change at every
trial. For weights of total M and threshold τ, isolate each atom above
τ as a singleton and greedily pack the remaining consecutive runs into
blocks of weight at most τ. There are O(1+M/τ) blocks since consecutive
greedy blocks within a run have combined weight above τ.

* In the forward trial partition by μ with τ = α/(4c). In a heavy
  row, at most 2c blocks can be partly included. None is a singleton,
  so at least α/2 of the mass lies in wholly included blocks. With b
  blocks, test the minimum of each block weighing at least α/(2b).
  A heavy row contains such a block, and its minimum covers the block.
* In a reversed trial μ is on original row names. Put the mass of
  each row at **each end** of each of its intervals. The total is
  at most 2c. Partition with τ = α/2. For a heavy column, the rows
  containing that column but missing part of its block have mass
  at most α/2. Indeed each has an interval end there unless the block
  is a singleton, in which case none misses any part. For each block
  contained in rows of total mass at least α/2 test its minimum.
  If z is the heavy column and y is a contributing row name, then
  y ≤ min(block) ≤ z in the original weights, exactly as required.

Keep the whole auxiliary sequence and use zero mass for inapplicable
endpoints. If an extremum is the target itself, its comparison is free.
Treat equality as a pass. A literal covered through the target itself
is strictly on the desired side because the literal names a different
label. The same trial accounting applies in both directions.

## Verification

[LocalSort.lean](../../LinearMatroid/LocalSort.lean) proves the degree
estimate, the median inequalities for sorted lists with repetitions,
the bounded disjoint packing meeting every heavy chunk, and the
cover by maximal representatives of overlapping rows. Rational masses
can be cleared to repetitions. The graph learning application, use of
the nominees, path bands, intervals and asymptotic bounds are written
arguments.
