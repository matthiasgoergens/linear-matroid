# Hiding almost every bit through repeated matrix translations

We can keep the [near-full entropy](SHELL_ROUNDS.md) of the binary
optimum and get the fixed-round exponent of the [selector
construction](TRANSLATION_LIFT.md) up to o(1). The same lift works at
every height. It also gives a leading constant of one in the lower
bound on the number of rounds with a linear comparison budget and
success tending to one.

## Statements

Use strict prices and free unweighted computation. For each sufficiently
large even n there is a public binary matrix partitioned into two
bases and a public prior on orders. The prior depends on the round
budget R. Write G for the cheapest basis. All logs are base two.

* For any fixed positive integer R take
  L = n^(1/(2^R−1) − o(1)).
* Alternatively take L = ceil(log n) and
  R = floor(log log n − log log log n − 3).

In either case after R batches with o(nL) expected comparisons,
**H(G | transcript) = n − o(n)** bits. Private coins may be included.
Even returning an arbitrary family of ≤ 2^((1−ε)n) masks containing
G with fixed positive probability costs Ω(nL) expected comparisons,
for any fixed ε > 0. All statements concern averages on the prior.

Yet **R+1 rounds and n+o(n) comparisons recover G on every promised
order**. In particular, under an expected linear comparison budget
an exact algorithm must have expected round count at least
(1−o(1)) log log n on the second prior. Stopping at R and listing the
answer if finished shows that the chance of finishing by R is o(1).
The same argument works with success tending to one. For success
bounded away from zero one gets Ω(log log n) expected rounds.

The first three fixed-round exponents are 2, 4/3 and 8/7 up to o(1).
The selector result retains its advantages of no o(1) exponent loss
and a separate multiset selection theorem. The present construction
uses ordinary pair comparisons. It leaves unrestricted adaptivity open.

## The two requirements on shifts

A child has matrix [I | A] with A invertible of side a. The parent
will consist of many translated copies, with a small unused boundary.
We need two facts for a random direction.

1. Every unwanted supporting row of a used column lies in a block
   that can be put earlier. This makes greedy see exactly A at entry.
2. Any two distinct labels have probability at most 1/(aL) of being
   in the same child, including rows with rows and columns with
   columns. This pays for exposing all 2a labels on a hit.

We arrange the first by positive definite **cross-side** differences
and the second by high-rank **same-side** differences. Allowing a
small rank deficiency here saves the auxiliary field coordinate
of the [field lift](LATTICE_ROUNDS.md#hiding-a-child-in-a-larger-matrix).

## A family of binary matrices

Choose the smallest integer t ≥ 4 with 2t⁴ − 6t³ ≥ log(aL). Put

    m = t³,   d = 2m,   r = 3t²,   q = 2^t.

Choose a family of *a* binary m by m matrices Kᵢ whose pairwise differences have
binary rank at least m−r. To see existence, there are at most

    2^m · 2^(m(m−r)) · 2^(r(m−r)) = 2^(m²+m−r²)

matrices of rank at most m−r. Choose m−r spanning column positions,
give those columns and supply coefficients for the remaining r.
Greedily choosing a matrix and excluding its translates by these
matrices gives at least 2^(r²−m) choices, enough for a.

From now on use **integer** matrices for the geometry. Set

    Bᵢ = [ 0   Kᵢ ],       Cᵢ = Bᵢ + (d+1) I.
         [ Kᵢᵀ 0  ]

Each Bᵢ−Bⱼ for distinct indices has rational rank at least d−2r
since a nonzero minor modulo two stays nonzero over the rationals.
The same holds for Cᵢ−Cⱼ. For every i,j the matrix D = Cⱼ−Bᵢ
is positive definite. Indeed the perturbation has entries bounded
in magnitude by one, so

    zᵀDz ≥ (d+1)‖z‖² − (Σ |zᵢ|)² ≥ ‖z‖².

## Placing copies and ordering the blocks

Directions are all v in {1,…,q}^d. For a symmetric matrix B define

    F_B(v) = (2Bv, −vᵀBv),      score_v(x,z) = vᵀx + z.

Coordinates consist of d horizontal integers and a height. For
boundary parameter h ≥ 2 use a box with horizontal side lengths
W = 16h(d+1)²q and height H = 16h(d+1)²q², starting at zero.
Each point has a row and a column of each index. The parent square
matrix contains the identity. For every A[i,j] = 1, every direction
u and every point x, put a one from row (i,x) to column

    (j, x + F_{Cⱼ−Bᵢ}(u))

when in bounds. The sum of horizontal coordinates strictly increases,
since every column sum of Cⱼ−Bᵢ is at least one and u is positive.
Thus the parent is invertible over the binary field.

For direction v and base point z take the child

    rows (i,z+F_{Bᵢ}(v)),      columns (j,z+F_{Cⱼ}(v)).

Use all base points with margins 4(d+1)q horizontally and
2(d+1)²q² vertically at both ends. These suffice by the entry
bounds and omit at most a 1/h fraction by summing the lost strips.
Children are disjoint by translation at each index.

Put unused rows first, visit children in decreasing score of their
base points, breaking ties publicly, then put unused columns last.
For a used column in child z, a supporting row coming from direction
u has putative base point z' satisfying

    z' − z = F_D(v) − F_D(u),     D = Cⱼ−Bᵢ,
    score_v(z') − score_v(z) = (v−u)ᵀD(v−u).

This is strictly positive unless u = v, when z' = z. The identity
row has score difference (d+1)‖v‖² > 0. A putative base outside the
used region means the row is already among the unused rows.
Consequently each diagonal child block is exactly A, and at entry
all other supporting rows have been contracted in span. The child
can use any internal order. The identity rows ensure all its own
coordinates are spanned at exit.

## Bounding collisions and decoding

If two labels share a child, their horizontal difference is twice
the corresponding matrix difference applied to v. On one side with
equal index distinct labels cannot share. Otherwise the matrix has
rank at least d−2r. Fixing the coordinates outside any independent
set of d−2r columns determines the remaining coordinates uniquely,
if a solution exists. Thus the collision probability is at most

    q^(2r) / q^d = 2^(6t³−2t⁴) ≤ 1/(aL).

We do not need to identify the direction from a colliding pair.
For decoding, take a central base point z. Compare the same row
index in children based at z+2eᵢ and z+(2s−1)e_height for
1 ≤ i ≤ d, 1 ≤ s ≤ q. To implement these comparisons **without v**,
take the actual row positions at these points, with no shifts.
Their true bases are translated together by −F_B(v) for the common
index, and the box margins leave them in the used region. Thus the
score differences are 2vᵢ−(2s−1), revealing v in dq comparisons.
The direction choices of all parents at one level can be decoded
in parallel once their label sets are known.

## Iteration and entropy

As in [the shell construction](SHELL_ROUNDS.md#hidden-groups-with-many-possible-bases),
start with b = ceil(log n) and an invertible binary leaf matrix
of side b with at least binom(2b,b)/4 bases in [I | A]. Independently
choose a uniform basis in each leaf, putting its winners in increasing
index and losers in decreasing index. One final parallel batch on
adjacent indices then decodes each leaf in 2b−1 comparisons.

At height j starting with j = 1 use independent uniform directions
and hⱼ = ceil(log log n)(j+1)². Repeat independent roots to fit n,
padding the remainder by parallel pairs in public order. Let aⱼ be
the side size, a₀ = b. For x = log(aⱼ₋₁ L) we have t = Θ(x^(1/4))
and 2t⁴ = x + O(x^(3/4)) by minimality. The exact side size is
aⱼ₋₁ W^d H. Thus

    xⱼ = log(aⱼ L) = 2x + O(x^(3/4) log x),      xⱼ ≥ 2x.

Indeed log hⱼ = O(log x) since x ≥ 2^(j−1) log(bL). The relative
errors sum to O(x₀^(−1/4) log x₀) by geometric growth. Multiplying
the factors gives xⱼ = (1+o(1)) 2^j x₀ uniformly through the root.

For fixed R take L = floor(n^(1/(2^R−1) − (log n)^(−1/8))).
Subtract log L from x_R. The explicit slack dominates the accumulated
error, giving a_R = o(n). For growing R, x₀ = (2+o(1)) log log n
and 2^R ≤ log n/(8 log log n), again giving negligible padding.
The decoding cost divided by n is at most Σⱼ dⱼ qⱼ/(2aⱼ), where
dⱼ,qⱼ are the parameters used in building height j. This is o(1)
since log(dⱼ qⱼ) = O(xⱼ₋₁^(1/4) + log xⱼ₋₁) and log aⱼ ≥ xⱼ₋₁.
This establishes the promised upper bound.

For the lower bound expose the direction of each clean parent
after fixing the next batch. Discard unused labels and children
hit internally, revealing those interiors. All previous replies
are determined outside the remaining clean children, so their
internal choices stay independent. As in the [lattice exposure](LATTICE_ROUNDS.md#why-previous-rounds-cannot-reveal-the-next-split),
a comparison belongs to at most one clean parent and incurs expected
damage at most 2a/(aL). After R rounds the expected number of labels
outside clean leaves is at most

    n Σⱼ 1/hⱼ + 2 E Q/L + padding = o(n) + 2 E Q/L

for Q comparisons. The [same counting proof](SHELL_ROUNDS.md#counting-after-the-exposure)
now applies. Each clean label contributes 1−o(1) bits on average
within its leaf. Conditional on the exposure, if at least (1−ε/4)n
labels are clean, even the entire list succeeds with probability at
most 2^(−εn/2). This proves both claims.

In particular the [lower bound on preparing menus of peelable
splits](SHELL_ROUNDS.md#consequence-for-preparing-splits) inherits
these stronger round bounds with the same menu and deficit constants.

## Checks

[Lean](../../LinearMatroid/MatrixRounds.lean) checks the quadratic
increment, its strict sign from bounded perturbations and the matrix
count exponent. [Small exact tests](../../scripts/check_matrix_rounds.py)
exercise the supporting score identity, child isolation, collision
multiplicities and decoding. The construction, counting of matrices,
probability argument and asymptotic bounds are written proofs.
