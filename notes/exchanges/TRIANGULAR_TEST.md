# Compare both minors at the same basis

[Witnesses on several chains](CHAIN_BARS.md) restore linear loss
when one surviving graph is a matching and cross-component exchanges
at the other basis are certified through a bounded number of sorted lists.

[Changing the common basis](MIXED_TESTS.md) reduces a logarithmic
test-cover lower bound to three tests on a binary family. A general
pivot criterion gives linear matching loss under a path condition.

In the [disjoint-pair problem](PAIR_BUDGET.md), put aside t ≤ k labels
from each side as before. We obtain **loss at most (c+1)k** if a
certain graph on the bad pairs is c-colourable. It suffices to colour
the backwards edges of just one fundamental graph. Arbitrarily long
paths, high degrees and large components are allowed.

The key is to contract the unused basis elements **before** scheduling
the tests. This can remove all the long paths that frustrated the
[adjacent-swap method](ADJACENT_BUDGET.md).

## A rank bound for two contractions

Let M have disjoint sets of labels U, F, J. On U form A by contracting
F and B by contracting J, discarding all other labels outside U in
each case. Suppose Y is a basis in both. For x outside Y in U write
C(x), D(x) for its fundamental supports in Y in A and B respectively.

Take distinct y₁,...,yₘ in Y and distinct x₁,...,xₘ outside Y. Require

* yᵢ belongs to C(xᵢ) and is absent from D(xᵢ).
* Every other selected yⱼ in either support of xᵢ has j < i.

Then

    m ≤ r_M(U) − |Y| ≤ r_M(J).

This works for arbitrary matroids. In matrix terms, in the selected
rows and columns one support is triangular with a full diagonal and
the other is strictly triangular in the same direction.

**Proof.** Start with S consisting of all unselected members of Y.
Scan x₁,y₁,x₂,y₂,... after S. In A, before xᵢ the labels already
scanned span exactly the same flat as the basis elements seen so far.
Indeed every earlier xⱼ was spanned by the time its yⱼ was included.
Thus xᵢ wins in A, since its support still needs yᵢ, and therefore
wins in the restriction of M to U. In B it loses because its entire
support is present. Each such win spends a unit of

    g(T) = r_M(T ∪ J) − r_M(T)

on the scanned prefix T. This quantity never increases. Its initial
value is r_M(J) since S is independent in B. Its final value is at
least g(U) = r_M(J) + |Y| − r_M(U). This proves the bound.

[Lean](../../LinearMatroid/TriangularTest.lean) proves the inequality
`bound` from the three marginal rank tests on **basis prefixes only**.
It checks that the previously scanned outsiders preserve the required
rank invariant and that the charges telescope. The support interpretation
and graph applications are written proofs.

## Only backwards arcs matter

Use U, A and B from the [pair reduction](PAIR_BUDGET.md). Both have
Y = {yᵢ} as a basis. In particular the fundamental supports C here
are at Y, **opposite** to the original reference basis of A.
Each C(bᵢ) contains yᵢ and otherwise contains only yⱼ with

    Q(yⱼ) < Q(bⱼ) < Q(yᵢ).

Indeed the original A supports of yᵢ at the b basis use bᵢ and
strict predecessor indices, with arcs j → i satisfying the displayed
inequality followed by Q(yᵢ) < Q(bᵢ). In topological order solve
for bᵢ in the span of yᵢ and its ancestors by the fundamental circuit.
The ancestors alone cannot span bᵢ since they are spanned by the
other b labels. This proves the support claim without a representation.

For a bad pair, yᵢ is absent from D(bᵢ). Otherwise the exchange
reverses in P and the two endpoints are in the same H component.
Draw j → i between distinct bad indices whenever yⱼ belongs to
either support of bᵢ. **Every induced acyclic subset has size at
most w = r_M(U) − |Y| ≤ t** by applying the theorem in topological
order. Here M is the matroid after removing common winners and losers.

In particular order by increasing Q(yᵢ) and form the undirected
graph K from just the backward arcs. All of them come from D and satisfy

    Q(yᵢ) < Q(yⱼ) < Q(bᵢ).

Each colour class of K passes the test, so at most cw pairs are bad
and the total matching loss is at most t + cw. Even the choice of
the order is flexible. Any topological order of the off-diagonal C
arcs works, and one can minimise the colouring cost over those orders.

For example, if each bᵢ has at most p such backwards neighbours yⱼ,
colour greedily in decreasing Q(yᵢ) order with p+1 colours. More
generally if there are m bad pairs and e edges of K then

    m² ≤ w (m + 2e).

Indeed the vertices preceding all their neighbours in a uniform
permutation form an independent set with expected size
Σ 1/(1+degree) ≥ m²/(m+2e) by Cauchy-Schwarz for m positive.
Thus superlinear loss in t would require diverging average backwards
degree even on the bad indices alone. No price comparisons are charged
for these arguments about two possible orders.

## A binary obstruction to both previous order tests

For n ≥ 2 take pairs (bᵢ,yᵢ), (aᵢ,dᵢ) for 0 ≤ i < n and helpers
(cᵢ,zᵢ), (vᵢ,wᵢ) for 0 ≤ i < n−1. First coordinates belong to G.
Use the [binary block completion](ADJACENT_BUDGET.md#opposed-chains-in-a-binary-matroid)
with s = 4n−2 ordinary labels and s extra labels on each side.
Specify the ordinary exchange matrices as follows.

* A₀ has the paired diagonal and bᵢ → zᵢ, vᵢ → yᵢ for each gap.
  Its off-diagonal part cubes to zero.
* D₀ has yᵢ → aᵢ, dᵢ → bᵢ, zᵢ → cᵢ, wᵢ → vᵢ wherever defined,
  plus zᵢ → bᵢ₊₁ and yᵢ₊₁ → vᵢ for each gap.

Use two lists

    L = b₀ z₀ b₁ z₁ ... bₙ₋₁
    R = yₙ₋₁ vₙ₋₂ yₙ₋₂ ... v₀ y₀.

On ordinary labels take P = c a L R d w and Q = w d R L a c,
where a single letter denotes its whole family in increasing index
order. Put extra G labels first in P and last in Q, and extra H
labels last in P and first in Q. The supports certify both optima.
The reversed G graph after removing the extras is exactly the paired
diagonal. The reversed H graph consists of the first four families
of D₀ edges. Both graphs are perfect matchings. Precisely the b,y
and a,d pairs are bad.

Every consecutive step of L and R is a common constraint of the
adjacent-swap test. Thus the b's must increase and the y's decrease
in every test order. Two distinct b,y pairs cannot both be consecutive
blocks. The same chains force at least n [common orders](DOT_LAYERS.md)
as well.

In contrast C is given by A₀⁻¹. Its submatrix on y rows and b columns
is the identity, as is its submatrix on d rows and a columns. The
corresponding D blocks vanish. **Two triangular tests suffice** for
all bad pairs. The example separates the tests, with t = s. It does
not refute linear matching loss.

[Executable checks](../../experiments/crossed_chains.py) verify both
orientations, the full inverse block, the two chains and the test
submatrices on selected sizes through n = 64.
