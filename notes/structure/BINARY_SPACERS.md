# Excluding repeated minors in binary matroid optimisation

**Update.** [A shorter rank proof](FLAT_PACKING.md) works over every
fixed finite field and more generally under a long-line exclusion.
It avoids Ramsey extraction and gives explicit bounds.

**Theorem.** Fix a finite list of nonempty binary matroids
N₁,…,Nₖ. Suppose linear comparison algorithms are available for each
class of binary matroids avoiding Nᵢ as a minor. Then linear comparisons
suffice on binary matroids avoiding

    N₁ ⊕ … ⊕ Nₖ

as a minor. This preserves deterministic bounds and also preserves
Las Vegas expected bounds on every fixed input. Repetitions are allowed.
Constants can depend on the list. Only weight comparisons count.

More generally let each entry be a finite nonempty family of nonempty
binary matroids. Assume a solver for each class avoiding **all** members
of one family. The conclusion holds on matroids avoiding **every**
direct sum obtained by choosing one member from each family.

For instance, for any fixed t, deterministic linear comparisons suffice
on binary matroids with neither t disjoint Fano planes nor t disjoint
dual Fano planes as a direct-sum minor. Here is the precise argument.
A bad slice for the [regular solver](MINORS.md#unconditional-applications)
has a Fano or dual Fano minor by
[Tutte's characterisation](https://arxiv.org/pdf/math/0202034#page=57).
In a long sequence of bad slices at least half contain the same one.
Apply the packing lemma below to that subsequence. This application
uses a weaker exclusion requirement than forbidding every mixed sum.
It also works with different fixed multiplicities for the two types.
It uses no conjecture about highly connected binary matroids.

The main point is how to disconnect many **ordered** copies. In a
binary representation their interactions can all be nonzero. We use
two intervening blocks at a time to remove a dimension of interaction.

## Splitting the real weight order

An ordered partition of the ground set gives slices

    (M / P) restricted to X,

one for each part X, with P the union of earlier parts. Call a slice
bad when none of the available solvers applies. Suppose every ordered
partition has at most K bad slices. This paragraph works for any
matroid and any specified terminal classes.

Stop at a good problem and use its solver. Otherwise select an exact
median by linear comparisons, partition, and split off the median as
a singleton. Solve the two sides, contracting all cheaper labels in
the expensive child. The median decision is a rank difference. Greedy
spans each cheaper prefix, so all answers lift exactly. At depth d
the bad calls are slices of a single ordered partition, inserting
skipped ranges as additional parts. Each has size at most n/2^d.
Thus the splitting cost is

    O(∑_{d≥0} min(n, K n / 2^d)) = O(n log(2+K)).

The terminal grounds are disjoint. Recognition and finding minor
witnesses can use exhaustive unweighted computation. We need no value
of K to run this algorithm.

## Packing lemma

Fix a list of connected binary matroids, allowing repetitions.
If sufficiently many slices each contain **each distinct type** as a
minor, the ambient matroid has the direct sum of the list as a minor.
The copies inside a single slice need not coexist.

This implies the theorem. In each bad slice choose one obstruction
from each family. By finite pigeonholing a long enough sequence has a
long subsequence with the same choices. Use the connected components
of those choices as the list, retaining multiplicities. All of them
occur as individual minors of every selected slice. The packing lemma
would give a forbidden direct sum, bounding K.

### Matrix bookkeeping

Write a binary representation in basis form [I | A]. A submatrix of A
is realised by contracting omitted basis elements and deleting omitted
nonbasis elements. Conversely any specified minor can be displayed
this way in a suitable basis. Start with an independent basis of the
contracted set, extend by a basis of the minor, then complete to a
basis of the original. Remaining minor columns are spanned before
completion, so additional basis rows do not affect them.

Choose a basis of each slice and concatenate. This is a basis because
each prefix of the chosen basis spans the corresponding prefix of
parts. In these coordinates A is block upper triangular. Diagonal
rectangles represent the slices. A change of basis in
an intervening slice can alter a cross rectangle, so we fix all basis
choices before extracting homogeneous submatrices.

Group the witnessing slices consecutively, one slice per distinct
type in each group. Use that slice to display its assigned type by the
basis construction above. Fill skipped slices with arbitrary fixed bases. Now form
one global basis and take the indicated submatrix. We have arbitrarily
many groups each with a fixed slot for each type. Dropping a slot is
just taking a further submatrix. All subsequent arguments use these
fixed coordinates.

### One connected type

Suppose there are arbitrarily long such examples missing a prescribed
number t of direct-sum copies of N. Pass to equal diagonal matrices D
by pigeonholing. Colour each pair of slots by its upper cross rectangle.
Finite Ramsey gives arbitrarily long homogeneous submatrices with the
same rectangle C above the diagonal and zero below. The number of
colours depends only on N. For completeness, repeatedly retain one
vertex and a largest single-colour class among its later neighbours.
With sufficiently many initial vertices we retain enough that the
outgoing colours of t' retained vertices coincide, for any desired t'.

Among templates (D,C) occurring to unbounded lengths in these
counterexamples choose one minimising the binary rank of C. If C is
zero we already have the direct sum. Assume C is nonzero.

The bipartite graph of ones in D is connected. Otherwise its components
separate the representation as a direct sum. Among all positions (r,c)
with C[r,c] = 1 choose one with shortest row-to-column path in D.
List the path as

    r₁, c₁, r₂, c₂, …, rₕ, cₕ

with r₁ = r and cₕ = c. On these row and column lists I,J the matrix
B = D[I,J] is lower bidiagonal with ones on the diagonal and just
below. A chord would shorten the path. Moreover

    C[I,J] = e₁ eₕᵀ.

Every other row-column pair on the path has strictly smaller distance.
In particular h = 1 is allowed.

### Why two intervening blocks work

Keep every third block. Use each of the two blocks between consecutive
kept blocks as a spacer. In a spacer retain only I,J temporarily.
Contract its nonbasis columns J and delete its old basis columns I
after the basis swap. This takes a minor. Gaussian elimination with
pivot rectangle B adds the product

    incoming[:,J] B⁻¹ C[I,:]

to every rectangle crossing that spacer, over GF(2). Indeed clear the
spacer coordinates of every later column by adding the corresponding
combination of pivot columns, then drop the spacer coordinates. Process
spacers left to right. The outgoing rectangles of the current spacer
are still C because previous pivot columns were zero on its rows.
For a fixed earlier kept row, the incoming vector z is the same at
every still later block. One spacer therefore sends it to

    T(z) = z + L(z),      L(z) = z[J] B⁻¹ C[I,:].

No diagonal or lower rectangle of a retained block changes.

Let p(z) be the parity on J and v the sum of rows I of C. The inverse
of B has ones on and below the diagonal, as is seen by forward
substitution. Hence L(z)[J] = p(z) eₕᵀ, and L²(z) = p(z) v.
In characteristic two this gives

    T²(z) = z + p(z) v.

Since v[J] = eₕᵀ, we have p(v) = 1. Thus T² is a projection. Every
positive even number of spacers gives exactly the same map. Its image
on the row space of C is the kernel of p in that space, of codimension
one since v belongs to the row space. The new homogeneous cross
rectangle therefore has rank **exactly one less**. The new length is
still unbounded, contradicting minimality. This proves the single-type
claim, including singleton loops and coloops where C was empty.

### Several connected types

Induct on the number of distinct types. Use the fixed groups above,
with one slot per type. Pigeonhole the diagonal matrices, then colour
pairs of groups by the entire array of cross rectangles between their
slots. As before we may assume constant arrays at unbounded lengths.

If every cross rectangle between *different* types vanishes, give
each type its own consecutive range of groups and retain only its slot
there. These ranges are already in direct sum. Apply the single-type
result independently in each range.

Otherwise some earlier type A has a nonzero rectangle to a different
later type B. Pair consecutive groups. In each pair the A slot of the
first and B slot of the second together represent the same **connected**
matroid W. Its fundamental graph joins the two connected graphs by a
nonzero entry. A fundamental edge puts the two endpoints in one circuit,
so graph connectivity suffices. W contains A and B separately as minors.

Each paired group is a slice containing W and each other type as
individual minors. To see this, first take the matrix on all retained
groups, then slice by paired groups. Diagonal rectangles give the
claimed minors by taking submatrices. Replace A and B in the target
list by as many copies of W as their combined multiplicity. The number
of distinct types drops. The induction hypothesis gives this new sum,
from which we recover the original by reducing separate copies of W
to A or B as needed. This completes the packing proof.

## Checks and limits

[Lean](../../LinearMatroid/BinarySpacer.lean) checks the two-pass Boolean
identity, the square correction given the restricted coordinates,
idempotence, proper image, path substitution and median tail bound.
The matrix-to-minor argument, Ramsey extraction and induction are
written proofs. [The checker](../../scripts/check_binary_spacer.py) performs literal
pivots on seven-block matrices and compares all surviving rectangles
with the formula, including the rank drop. It also exhibits a case
where one spacer per gap does not preserve homogeneity.

This proof depends on binary arithmetic. It does not supply a solver
for an arbitrary single connected excluded minor, nor for unrestricted
binary matroids. The Ramsey bounds can be very large.
