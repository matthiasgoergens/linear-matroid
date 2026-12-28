# Two tests per step remove the iterated logarithm

**Update.** [Path halving](PATH_HALVING.md) removes the path-length
restriction by changing the comparison graph between levels.

Let D be a graph of known strict weight comparisons on n labels,
oriented cheaper to dearer. Break ties by label. Put

    L = ∑_v log₂(1 + undirected degree of v).

**Theorem.** In [pooled search](CHAIN_CLAIMS.md) suppose every pair
of opposite claims conflicts via a directed path of at most r edges
in D. For fixed claim length d, fixed ε > 0, r ≥ 1 and at most n
targets, the following tasks take O(r(n+L)) expected comparisons
on every input.

* If every target has a satisfied claim, determine all signs exactly
  under that promise.
* With no promise, predict the signs with at most h + εn mistakes,
  where h targets have no satisfied claim.

In particular this is **linear for bounded-length paths in any sparse
comparison graph**. The earlier [separate degree bands](LOCAL_SORT.md#paths-of-length-at-most-r)
incurred a cubic iterated logarithm even for paths of length two.
The new bound allows arbitrarily many bands without a factor for
their number. Only preparation is randomised. Unweighted computation
may be exponential.

For matroids choose any families of [redirected proofs](REDIRECT.md)
for membership and nonmembership. They can use arbitrary other known
comparisons for their validity. The path requirement concerns how
we separate opposite claims. For each loss claim T requiring all its
labels cheaper than the target x and each win claim U requiring all
its labels dearer, we need z in U and y in T joined by such a path
from z to y. Equality is a path of length zero. As before, expected
h ≤ n/32 on each minor and ε = 1/96 suffice for [exact linear
repair](../repair/SQUARE_REPAIR.md) given a linear preparation. No restriction
is imposed on the matroid. Finding such a preparation is still open.

## What one trial needs

During a loss trial the current pool consists of weighted records
naming nonempty loss claims. Choose a record by weight, then a uniform
endpoint y of its claim. This defines a distribution μ on labels.
A row R(z) contains the endpoints y reachable from z in at most
r steps. We may use any subset of those pairs sufficient to witness
the conflicts. For each opposite claim U, the union of its rows has
μ-mass at least 1/d, so one row has mass at least α = 1/d².

We will find at most 8/α test labels with two guarantees in the
partial order learned by the algorithm.

1. Each row z of mass at least α has some test v with z ≤ v.
2. For each test v the labels known to be ≥ v have mass at least α/4.

Compare the tests to x. If all are ≤ x, every opposite claim is
impossible since its endpoints exclude x. If a test exceeds x, delete
the records requiring a label at least that dear. They have at least
α/4 of the pool weight. A test equal to x passes for free. Use the
reversed graph and order for a win trial. The [record count and
weighted skip bounds](CHAIN_CLAIMS.md#dropping-the-promise) now apply
unchanged with α/4 as the deletion fraction within a pool. These give
O(n) comparisons after preparation. Empty families can be decided
directly in the direction of the other family.

## Preparing the comparisons

Give each label an integer level. For now these levels are arbitrary.
Choose a witnessing path for each pair in the rows and give the pair
the **maximum** level c(z,y) along the path. For each threshold i,
let Hᵢ be all labels of level at least i. Compute

    Aᵢ(z) = cheapest member of Hᵢ reachable from z,
    Bᵢ(y) = dearest member of Hᵢ from which y is reachable.

Allow paths of any length here, including zero. Leave a missing A
undefined and represent a missing B by a formal bottom below all
labels. For a high pair, meaning c(z,y) ≥ i, some h on the path is
in Hᵢ. Hence the preparation certifies

    z ≤ Aᵢ(z) ≤ h ≤ Bᵢ(y) ≤ y.                              (1)

Whenever defined, z ≤ Aᵢ(z) and Bᵢ(y) ≤ y hold independently of
the path level.

A low pair has c(z,y) ≤ i. The endpoints have undirected distance
at most r in the graph induced by levels at most i. For all labels
u,w at distance at most 4r in that graph, learn the comparison
between Aᵢ(u) and Aᵢ(w), and between Bᵢ(u) and Bᵢ(w), omitting
trivial and undefined comparisons. Both inequalities defining low
and high are inclusive. This overlap is needed for median ties.

## One sweep over the heavy rows

While rows of mass at least α remain uncovered, do the following.

1. In each such row take the μ-weighted median of c(z,y). Choose
   a row s with **smallest** median i. In row s the low endpoints
   Y have mass at least α/2. In *every* remaining row the high
   endpoints have mass at least α/2. In particular Aᵢ(z) exists
   and is known to precede or equal that much mass by (1).
2. Sort Y by Bᵢ(y) using the prepared comparisons. Indeed any two
   members are within 2r via s in the low graph. Let q be a weighted
   median of those values, bottom first. Take the chunk C of y in Y
   with Bᵢ(y) ≤ q. Its mass is at least α/4.
3. If q is real, nominate q. It precedes or equals every y in the
   upper half, of mass at least α/4. For any row z touching C via
   a high pair, (1) gives z ≤ Bᵢ(y) ≤ q. If q is bottom there can
   be no such contact.
4. Among all remaining rows z touching C via a low pair, nominate
   the **maximum of Aᵢ(z)**. This list includes s. For any two
   such rows the walk z, y, s, y′, z′ uses four low paths, possibly
   backwards. It has length at most 4r in the low graph. So the
   maximum is known. It covers every low contact and, being one
   row's own A value, precedes or equals mass at least α/2.

Remove every row touching C. Each is covered by one of the two
nominees. No subsequent chunk can intersect C since it lies inside
a remaining row. Thus there are at most 4/α iterations. Neither
the distribution nor the set of heavy rows was needed during
preparation.

The median order is important. Picking the smallest median lets us
use the same A threshold for **all** low contacts. A separate search
at each possible level would lose this sharing.

## Cost of all thresholds

Use level zero when log₂(1+degree) ≤ 1. Otherwise round that logarithm
up to the next power of two, with 2^i giving level i. Write Nᵢ = |Hᵢ|.
Double counting gives

    ∑ᵢ Nᵢ 2^i = ∑_v ∑_{i=0}^{level(v)} 2^i ≤ 4(n+L).

At i with Nᵢ positive, [set extrema](../../THEORY.md#verification-and-sampling)
on at most 2n sets of **Nᵢ keys** cost O(Nᵢ log₂(2+n/Nᵢ)) expected
comparisons. The low graph has maximum degree plus one at most
2^(2^i). Counting walks with waiting steps bounds the number of
requested A and B pairs by 2n · 2^(4r·2^i). Their graph has only
Nᵢ vertices. By indegree encoding and arithmetic-geometric mean, a
graph on N vertices with m edges has at most (1+2m/N)^N acyclic
orientations. [Graph learning](../entropy/STAR_ENTROPY.md) therefore costs

    O(Nᵢ [log₂(2+n/Nᵢ) + r 2^i])

in expectation even though the requested graph depends on the
extrema. Use the pointwise bound with the uniform orientation menu
of that graph. Reverse trials share the same data since reversal
interchanges the two extrema.

For the remaining logarithm use

    log₂(2+n/Nᵢ) ≤ i + log₂(2+n/(2^i Nᵢ)) ≤ i + 1 + n/(2^i Nᵢ).

Thus the extra terms sum to O(n+L) as well. This is where it matters
that even the many low labels only request comparisons **between
high labels**.

## Overlapping groups and more general levels

A direct application allows conflicts given by rectangles Zⱼ × Yⱼ
of known inequalities, with total incidence ∑ⱼ (|Zⱼ|+|Yⱼ|) = O(n).
Introduce one auxiliary vertex per nonempty rectangle, valued at
max Zⱼ, and arcs from Zⱼ to that vertex and on to Yⱼ. Find these
maxima in linear comparisons by scanning. This gives paths of length
two even if the expanded list has quadratic size. Auxiliary keys
are represented by their original labels. Use weak inequalities,
break ties for extrema consistently, and collapse repeated keys
when asking for orientations. Only the original endpoints are
charged in the records. This also works for a layered network
of bounded depth and O(n) arcs that certifies the desired endpoint
inequalities. Remove auxiliary nodes off all terminal-to-terminal
paths and propagate the maximum incoming original key at each
auxiliary node in topological order. Every arc then respects weak
order because each original terminal precedes every terminal it can
reach. Comparisons to a test equal to the target pass as above.

More generally, the sweep uses no degree information. The same
proof needs only a hierarchy Hᵢ in which every pair of level at least
i has a witness in Hᵢ between its endpoints, and a known undirected
graph joining every pair of level at most i. If that graph has at
most Mᵢ ordered pairs within distance four, preparation costs

    O(∑ᵢ Nᵢ log₂(2+(n+Mᵢ)/Nᵢ))

for positive Nᵢ. Use all known predecessors and successors when
forming the two extrema. One possible next step is to seek such
hierarchies of low cost for long directed paths.

## Verification boundary

[BandSweep.lean](../../LinearMatroid/BandSweep.lean) checks the high
inequalities, distance composition, the two-test implication under
the median and maximum hypotheses, and iteration with a disjoint
mass charge. [LocalSort.lean](../../LinearMatroid/LocalSort.lean) checks
the weighted median inequalities with masses cleared to repetitions.
The choice of levels, comparison costs and assembly are written proofs.

[The executable check](../../scripts/check_band_sweep.py) simulates only the
comparisons specified above. It uses arbitrary levels, tests both
directions, and checks every nomination and removal against the
transitive closure of what was learned.
