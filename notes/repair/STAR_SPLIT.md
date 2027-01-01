# A single shared quota gives a laminar correction

[Two hidden coordinates per row](QUOTA_FRAME.md) give frame corrections at unit quotas, with a gammoid characterisation for rank-one projections.

Use the [shared-quota model](QUOTA_CORNERS.md). Rows are arbitrary
matroids, each with at most one occurrence per visible key and one
per hidden coordinate. There are m visible keys, h interior hidden
quotas q_z of degrees d_z, and B = Σ min(q_z,d_z−q_z). The minority
mass k counts visible occurrences disagreeing with the majority at
their key in the actual projected optimum.

**First result.** If each row contains at most one hidden coordinate,
both ordinary solver volume and extra comparisons are

    O(m + √(m(k+B)))

in expectation on each order. There is no hidden dimension penalty.
In fact B may be replaced by the sum of the actual rank changes
from the nearer endpoints. The argument combines [row retirement](RETIRE_VOTES.md)
with [laminar optimisation on repeated keys](../batches/LABEL_LAMINAR.md).

**Second result.** Partition each row publicly into pieces having
at most one hidden coordinate each. Two fully separable versions of
the rows give a lower and upper projected basis. Let Δ be the
difference of their ranks, known without comparisons. The cost in
each currency for the original instance is at most

    O(m + √(m(k+B+Δ)) + min(Δ, √((m+h)(Δ+B)))).                (1)

In particular Δ = O(m) suffices regardless of h. When h = O(m),
Δ = O(m+B) suffices. The bound refers to the chosen partition.
All partitions can be searched without comparisons.

## One star

The rows containing a given hidden coordinate z form a star. They
may share visible keys with other stars but the visible labels are
distinct. Rows without hidden coordinates are separate. Work first
with q = q_z ≤ d_z/2. At quota zero solve the row restrictions to
visible labels. Call their union of bases A. Increasing to q can
only remove winners by [price monotonicity](QUOTA_CORNERS.md#two-corrections-of-total-rank-at-most-b).
Thus we need only the restriction of the new matroid to A.

For each row let Aᵢ be its visible basis. If the hidden occurrence
is outside its span, count the row towards f. Otherwise record the
visible part Cᵢ of the fundamental circuit of that occurrence over
Aᵢ. A loop gives the empty set. For Y ⊆ A the hidden occurrence in
this second case is spanned by Yᵢ precisely when Cᵢ ⊆ Yᵢ.
The two candidates in the projection therefore have minimum

    g(Y) = |Y| + min(0, f + #{i : Cᵢ ⊄ Y} − q),

where the set count runs only over recorded circuits. Subtract
g(∅) to normalise. For X ⊆ A the dual rank on the restriction is

    |X| + g(A−X) − g(A) = min((q−f)₊, #{i : Cᵢ ∩ X ≠ ∅}).

The Cᵢ are disjoint because each belongs to its own row. This is a
partition matroid truncated at (q−f)₊, with all other elements loops.
Choose at most one per part and the prescribed total rank, in
reverse priority order. Removing this dual basis from A gives the
new answer. Once A is known the parts require no comparisons.

If the nearer endpoint is d_z, dualise the whole star and reverse
the strict order, including ties. Its new quota is d_z−q_z. At
the end complement the answer. Separate the two orientations into
two batches, so every call in a batch uses the same comparison
order. No assumption on visible row rank is needed.

The difference between an endpoint basis and the desired basis is
the rank change, at most min(q_z,d_z−q_z). Let J sum these changes.
The endpoint minority masses for the two orientations together
are at most k+J. Indeed take the original majority targets, flip
them in the dual batch, and charge only the changed occurrences.
[Retirement](RETIRE_VOTES.md) solves all endpoint rows within
O(m + √(m(k+J))) of each currency. All correction ranks total J,
so the two laminar batches use O(m log₂(2+J/m)) extra comparisons,
which fit the same bound. This proves the first result.

## Cut a row without losing the bracket

In each row with ground E, rank r and partition into pieces P,
replace the row in two ways:

* Upper rows are the restrictions to each P.
* Lower rows are the contractions of E−P onto P, one per P.

The two direct sums on E have ranks u and l. Both u−r and r−l
are nondecreasing set functions. Indeed the marginal in the
restriction sees only the local predecessors, and in the contraction
it sees all outside elements. Diminishing returns puts the original
marginal between them. The same statement holds on joint visible
and hidden bits after summing rows, tying hidden occurrences and
subtracting the common quota cost.

Here is why the bracket survives minimisation. Let F be the lower
joint objective and F+D the upper, with D nondecreasing. For nested
visible sets S ⊆ T take x attaining the upper minimum over T and y
attaining the lower minimum over S. Their meet and join are feasible
over S and T respectively. By submodularity of F and D(x∧y) ≤ D(x),

    (F+D)(x∧y) + F(x∨y) ≤ (F+D)(x) + F(y).

Thus the difference of projected objectives is nondecreasing too.
Normalising changes only a constant. Apply the argument to both
adjacent pairs. Along the actual order the three greedy bases obey

    lower ⊆ actual ⊆ upper.

Moreover the projected rank gap Δ is bounded by the unprojected
gap Σ_rows (u(E)−l(E)). Indeed the increase of the minimum at full
input is at most the maximum joint penalty, and the increase at
empty input is nonnegative. For two pieces the row gap is twice
the usual connectivity r(P)+r(E−P)−r(E). For any partition the
direct formula is

    u(E)−l(E) = Σ_P [r(P)+r(E−P)−r(E)].

In particular splitting off all but one hidden occurrence as
singletons costs at most twice the number split off, by applying
the two-piece estimate successively. If the bipartite graph of
rows and hidden coordinates is a forest, the number split off
is at most h, even when the hidden degrees are unbounded. More
generally it is at most h plus the cycle rank of that graph.

Solve both split instances by the first result. Each has minority
mass at most k+Δ. Contract the common winners in the actual projected
matroid and delete all common losers. The Δ remaining visible labels
can be solved directly. Alternatively use the [projected leaf
bound](QUOTA_CORNERS.md#a-projected-solve-on-a-filtered-leaf), since
these visible minors preserve the original quota presentation.
This proves (1). In particular a forest with h = O(m) has no
repeated hidden-coordinate charge.

## A general limitation

In the universal representation with a separate hidden coordinate
for every physical label, the original matroid is a single row on
all hidden coordinates. If it has no loops or coloops, splitting
that row into singletons makes its upper row free and its lower row
all loops. With quota one on each link the two projected visible
bases are the full and empty sets. Thus Δ can equal the original
volume. A useful partition or a different presentation is essential.

[Lean](../../LinearMatroid/StarSplit.lean) checks the dual rank
formula, the marginal and uncrossing arithmetic, and the bracket
charge. The [small check](../../scripts/check_star_split.py)
tests 8,788 dual subset ranks and 311,040 projected brackets.
The structural proofs and algorithmic composition are written.
