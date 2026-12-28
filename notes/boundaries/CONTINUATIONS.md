# Exactly what can a continuation ask?

A summary of a block A can preserve its original labels, a partial
order and other information derived from comparisons. Later it sees
the rest of the instance B. Which queries about A must it support?
There is an exact answer in the model counting **further comparisons
within A**. This is one part of the total comparison bill.

## An arbitrary matroid cut

Fix an unweighted matroid M on the disjoint union of A and B.
Use decreasing greedy in a common strict priority order. Fix any
preprocessing transcript on A, and let P be the resulting promises
on its order. In the usual comparison-tree model these are just the
linear extensions of the comparison poset. Require correctness for
every consistent order and every continuation. Let D(P,N) denote
the minimum worst-case number of comparisons for finding the greedy
basis of N on A under those promises, with N known for free.

**Theorem.** The optimal deterministic worst-case number of additional
A-to-A comparisons to find the global greedy basis is exactly

$$
                 \max_{X\subseteq B}D(P,(M/X)|A).
$$

The same reduction works for worst-input expected complexity of exact
randomised decoders. The transcript is fixed before this query begins.

**Lower bound.** The continuation may put all of X first, then A, then
the rest of B. Fix both outside orders by label. Every comparison
involving B can now be simulated without reading any unknown priority.
On A, greedy sees exactly the contraction by X, even when X is dependent.

**Upper bound.** In the actual interleaving, decide each outside label
y by testing whether it raises the rank of the entire set preceding y.
That set is known from comparisons incident to y. In particular we
never compare two A labels to identify the outside winners S.

Now make a *single* query for the greedy basis of (M/S)|A. Every basis
of this minor, together with S, is a basis of M. The global greedy
basis belongs to that class and is lexicographically first in the
priority order. Fixing its outside elements therefore leaves exactly
the lexicographically first inside answer. This proves the reduction.
The rank-test proof in [Deferred.lean](../../LinearMatroid/Deferred.lean)
removes earlier rejected outside labels and moves later accepted outside
labels ahead of each tested inside label.

The straightforward upper bound also spends at most
$|A||B|+\binom{|B|}{2}$ comparisons involving B. That expense is real
when counting total comparisons. The equality isolates the internal
subproblem and does not establish a linear total bound.

**Perfect summaries.** Zero further internal queries suffice exactly
when every one of these minors has a fixed greedy answer on P. Testing
only X empty and X equal to B loses the intermediate queries. In fact
if M consists of parallel pairs straddling the cut, both endpoints
are trivial and every intermediate query is trivial as well, since
each element of A is either a loop or a coloop in the resulting minor.
The outside still decides which.

## A graphic interpretation

Let A be all spokes from a hub to vertices V. Let B be the edges of
an arbitrary graph H on V, with no edge incident to the hub. Contracting
X makes the spokes parallel inside each component of (V,X). Distinct
components give independent choices. Thus every query is exactly a
batch of disjoint maxima, one for each part of a partition of V into
connected sets of H. Conversely every such partition is obtained by
taking a spanning tree inside each part.

For zero further internal comparisons it is necessary and sufficient
to know the maximum on every connected vertex set. Necessity follows by
leaving the remaining vertices as singletons. Two examples illustrate
the dependence on the graph.

* **Path.** The connected sets are intervals. Store the maximum
  Cartesian tree of the spoke priorities in path order. Its root is
  the maximum and its two children recursively describe the left and
  right subarrays. For an interval, descend while the root is outside
  it. The first root inside is the desired maximum. Construct the tree
  left to right with the right spine on a stack. Pop smaller keys,
  attach the last popped subtree as the new left child, and attach
  the new key to the surviving spine. This preserves the inorder and
  heap properties. Each label is pushed once and popped at most once,
  giving fewer than 2|V| comparisons for nonempty V. The summary
  supports all future partitions without any more spoke comparisons.
* **Star.** Give the centre spoke the lowest priority. The centre
  together with any two other vertices is connected. Its maximum
  reveals the order of that pair. A perfect summary must distinguish
  all (|V|−1)! orders of the other spokes. This occurs already for a
  simple graph with H a tree.

An exact partial-order test follows. For each vertex v remove every
vertex known to be strictly above v in P. In the remaining graph find
the component containing v. Every other vertex in that component must
be known to be below v. Otherwise it contains an incomparable u.
To see why this matters, v can win the component in some linear
extension, and another extension puts u above v. Conversely if the
test passes for every v, choose any maximal element of a connected
set under P. Its component in the test contains the whole set, so
the winner is forced. All these tests are on unweighted data.

## The KKZZ analogy and its limit

Kaplan, Kozma, Zamir and Zwick,
[Selection from heaps, row-sorted matrices and X+Y using soft heaps,
Section 4](https://arxiv.org/pdf/1802.07041#page=11), exploit the
order already present inside each row. For m sorted rows the top k
items form a prefix in every row (rows ordered best first). With
k_i winners in row i, Theorem 4.4 for k at least 2m and Theorem 4.1
for smaller k give the output-sensitive bound

$$
               O\left(m+\sum_i\log(k_i+1)\right).
$$

This applies directly when a continuation minor is uniform. For a
direct sum of uniform matroids, filter each sorted row into its
nonempty pieces in the summands and apply the result separately.
The number of pieces, not just the number of input rows, now matters.

**Two sorted rows already separate the problems.** Take a path of m
links, each consisting of two parallel edges a_i and b_i. Give both
rows in decreasing order. Make every edge of link i heavier than
every edge of link i+1. The winner inside each pair remains an
independent bit. Greedy must choose one edge per link. Even with m
even and the promise that exactly m/2 winners come from each row,
there are $\binom{m}{m/2}$ possible answers and the deterministic
worst-case comparison cost is at least m−O(log m). Without the count
promise the exact worst-case cost is m. This is a graphic matroid.
The rows are sorted, but the selected items need not be prefixes.
Thus row counts alone cannot give a KKZZ bound for arbitrary matroids.

## Directions

1. For a given cut, which partitions into chains keep the number of
   relevant pieces small **across all contracted minors**? A single
   common ordering is far more useful than a different one per query.
2. In a binary representation, each X specifies a projection modulo
   its span. Which distinct projections induce genuinely different
   greedy decisions? The family of spans can be much smaller than the
   family of labelled continuations.
3. Can the outside winners be identified at low total comparison cost
   without discovering the entire cross order? For a single outside
   element a linear scan works. The all-pairs method above repeats the
   scan and can spend quadratically many comparisons.

## Checks

Run `python3 -B scripts/check_deferred.py` for exhaustive small binary tests
and seeded larger instances. The tests check both interleaving and
prescribed-contraction directions. The Lean theorem
`Deferred.contract_outside` checks the central rank identity under
the unit-marginal and diminishing-returns axioms. The decision-tree
equivalence, graph applications and two-row example are written proofs.
