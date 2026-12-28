# A basis of all true comparisons

[Alternating half samples](CELL_SPAN.md) sharpen this to expected
O(n log₂(2+r/n)) comparisons, also for integral submodular functions.

Give each row and column a key. There are at most n of each, and a key
may appear on both sides. Break ties consistently. A cell (i,j) is active
when its row key is cheaper than its column key. Give the **cells** any
known auxiliary matroid. Unwanted cells can be loops.

**Theorem.** A basis of the active restriction can be found with
expected O(n + r) key comparisons on every input, where r is the
actual rank of the active cells. No bound on the ambient rank is needed.
The algorithm never needs r. As usual structural operations are free.

For instance, in any given graph we can find a spanning forest of
the edges oriented as requested, even if their directions collectively
encode a sorting problem. Use the graphic matroid on the requested cells.
Below we apply this to **arbitrary** matroids and also find the
[finest prefix decomposition](../projections/PREFIX_BLOCKS.md) for represented ones.

## Algorithm

Keep an independent set of true cells, contracting them as we go.
A recursive call must span all true cells in its rectangle modulo
the contractions at entry. Split rows as follows, with p = 1/16.

1. Sample each row independently with probability p. Recursively
   solve the sampled strip. Its true cells are now spanned.
2. Start with all other rows pending. While more than pn are pending,
   for each such row form the set of columns whose cells would increase
   current rank. Find the maximum column key in each nonempty set.
   If the set is empty or the maximum fails the comparison, retire
   that row. Otherwise report the winning true cell and keep the row
   pending. After the batch, insert the reports, skipping dependencies.
3. Recursively solve the remaining pending strip.

Each batch costs expected O(n) by [set maxima](../../THEORY.md#verification-and-sampling).
Retired rows remain covered as the closure grows. Even if a reported
cell is dependent by insertion time it was independent of **all**
previous rounds. Thus within each row the reports are independent
over the sampled strip. Every nonfinal batch has more than pn reports.
This proves termination of the loop and correctness given the child calls.

In one round split rows, and within each child split columns (reverse
the comparison and use minima). Use the current maximum side as n in
each split. After these two splits each grandchild starts a new round.
For original side N stop at depth 2⌈log₂(N+1)⌉ rounds and scan all
remaining cells directly. Empty rectangles cost nothing.

## Why overlapping reports are affordable

This is the [graph entropy proof](../entropy/STAR_ENTROPY.md) with rank in place
of entropy. Fix the entire input order. In a call write f for rank
after the entry contractions, and f(U|V) = f(U ∪ V) − f(V).
Write X for all true cells here, X_S for those in rows S and X_i
for one row. Use potential

    Φ = f(X) + E f(X_T) + E f(X restricted to columns D),

where T and D are fresh rate-p samples. They are for analysis only.
In particular Φ ≤ 3f(X). Child potentials use the contracted rank
at their own entry.

Let A be the actual pilot rows, Y_i the reports from outside row i,
Y their union, F the remaining rows. Put J = f(Y|X_A).
The full-rank account pays at least J beyond the children, whose
contributions are f(X_A) and f(X_F | X_A ∪ Y). The column account
does not increase in sum. Couple the column sample across children.
The first gets the sampled columns in A and the second conditions
on at least these cells. The same argument on rows gives a saving of
at least

    D₀ = E [ f(X_T) − f(X_{A∩T}) − f(X_T | X_A) ].

Indeed the second child's sampled rows are F ∩ T, and conditioning
on all of X_A can only decrease their gain. This works for adaptive
F since T is independent of the computation.

Now put B = T − A. For fixed samples,

    ∑_{i∈B} |Y_i| ≤ J + ∑_{i∈B} f(X_i | X_A) − f(X_T | X_A).

To see this, replace |Y_i| by f(Y_i | X_A) using row independence.
Reveal B in any order. The loss of marginal rank from conditioning
also on earlier reports is bounded by the loss for the full row
conditioned on earlier full rows. First enlarge the conditioning
set, then enlarge the row, using diminishing returns in each step.
Sum and telescope. The joint report gain on B is at most J.

On averaging, the left side is p E∑|Y_i|. In the marginal sum on
the right we can replace X_A by X_{T−i} **in expectation**, since
given i in T − A the two masks on other rows have identical laws.
The resulting sum is at most f(X_T) − f(X_{A∩T}) by revealing the
intersection first and then B, and using diminishing returns again.
Consequently

    p E∑|Y_i| ≤ E J + D₀ ≤ Φ − E[Φ₁ + Φ₂].

If there were k batches then nk ≤ n + ∑|Y_i|/p. Thus the expected
batch cost is O(n) plus a constant times the expected potential drop.
This is why a rank much larger than the current side causes no problem.

Over a round the three split bounds telescope. The expected total
of grandchild maximum sides is at most 8pn = n/2. Indeed the row
counts of the two strips sum to at most 2pn in expectation, each
count is copied twice, and the four column counts together contribute
at most 4pn in expectation. Thus side costs sum to O(N), potential
costs to O(r), and terminal scans cost at most N times the remaining
sum of sides, hence O(1) in expectation.

## Application to any reference basis

Given B, use outsiders as rows and insiders as columns. Keep the
cells for which exchanging the two preserves basishood. Active cells
are exactly improving exchanges. The forest above recovers **all**
their components with expected O(n) comparisons. By the
[improving cut theorem](../exchanges/IMPROVING_CUTS.md), solve each component U
in (M / (B − U)) restricted to U and unite the answers. No extra
comparisons are required for composition. This gives linear cost
for bounded components and more generally whenever the sum of
|U| log |U| is linear. The choice of B matters. Even a uniform
matroid can give a single complete bipartite improving graph.

One can choose a separator **after** seeing a sparse certificate.
For positive integer d, assign each vertex i a public vector p_i
of length d. Use the vector matroid with edge ij represented by

    e_i ⊗ p_j − e_j ⊗ p_i.

It has rank at most dn. The returned edges preserve connectivity
on every induced set {i : h(p_i) ≠ 0} simultaneously, for all linear
functionals h. Apply h to each vertex block i and multiply that
coordinate by h(p_i). Each edge maps to h(p_i)h(p_j)(e_i − e_j).
Spanning persists under this map, and a path cannot be missing
between the ends of a surviving edge since summing coordinates on
one component would detect it. Take p_i = (1,i,…,i^{d−1}) over
the rationals. A polynomial with the deleted vertices as roots
handles **every deletion of fewer than d vertices**.

Thus for every partition, the minimum vertex cover size of the
crossing improving edges, capped at d, is exactly preserved in
expected O(dn) comparisons. A proposed cover of size below d works
iff after its removal all components lie within blocks. The same
edges certify this for all proposed partitions. Giving many labels
the same public index also permits removing entire colour classes.

## Finest prefix split over any field

In the two-basis setting represent C by the coordinate vectors and
B by the columns of an invertible matrix A. For old indices x,y use
the public vector

    v_xy(c) = (A⁻¹)_{y,c} A_{c,x}.

Find a basis of the vectors with x cheaper than y in expected O(q)
comparisons for q old labels. A cut S of C respects every old prefix
iff its indicator annihilates these vectors.

Indeed for a prefix let V be the span of its columns and P the
coordinate projection onto S. The images of the two coordinate
spaces in the quotient by V split directly iff PV ⊆ V. A vector
in V gives two opposite images, and conversely every intersection
comes from such a vector. In the old basis, preserving all prefix
spaces says exactly that A⁻¹PA is upper triangular in weight order.
Its entries below the diagonal are the indicated dot products.
Enumerate the passing cuts for free and group labels separated by
none. These are the finest blocks, since each passing cut is a union
of components at every prefix. Equivalently the whole annihilator
consists of vectors constant on each block. For a general diagonal
mask preserving all prefixes, polynomial interpolation projects
onto each colour class, so each class passes. This also justifies
grouping by residues of unit vectors modulo the equation span.

This eliminates the sequential minima in block discovery. It leaves
the optimization inside the blocks open in general.

## A limit of decoding only the flat

Even selecting q of 2q labels cannot be decoded solely from the
closure of true cells of a single fixed auxiliary matroid of
linear rank. Use a random order, with X the first half and Y the
second. Swap the last x of X with the first y of Y. The answer
changes. At least one of xy and yx must raise rank over the common
active cells, or the closures coincide. By swap symmetry xy does
so with probability at least half. Then xy is a coloop among the
q² cells X × Y, since every other such cell is common. Conditional
on X,Y the pair is uniform. Hence some such rectangle has at least
q²/2 coloops. This argument allows unused cells as loops. It does
not constrain adaptive calls, the particular returned basis, or
information in the comparison trace.

## Checks and scope

[ActiveSpan.lean](../../LinearMatroid/ActiveSpan.lean) proves the submodular
report inequality, chain bound and sample account inequality.
[StarEntropy.lean](../../LinearMatroid/StarEntropy.lean) proves the mask
averaging identity and conditional cost arithmetic. The recursive
algorithm, application reductions and lower bound are written proofs.
Run `python3 -B scripts/active_span.py` and `python3 -B scripts/binary_flag_masks.py`
for tests against direct span computation and all prefix cut ranks.
The prototypes scan sets, so these test correctness only.
