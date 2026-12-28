# Pay for three-row certificates by estimating win counts

[Randomising the starting density](SMOOTH_COLOURS.md) now gives arbitrarily small recursive volume for every fixed witness size.

[Overlapping groups](GROUP_COLOURS.md) cover four-row witnesses containing any suggested pair, and give a second-moment bound for winners with many alternative pairs.

Fix any basis B of rank q on n labels, with a strict cheap-first order.
Write F(T) for the free optimum after contracting B − T, for T ⊆ B.
It has size |T|. Releasing more rows preserves every free winner.
Write

    U₃ = ⋃_{|J|≤3} F(J),       H(T) = ⋃_{|J|≤2} F(T ∪ J).

**Reduction.** For every ε > 0 there is a constant λ > 0 and a
randomised procedure returning only global winners. On every input,

* the expected number returned is at least λ |U₃|,
* the expected total ground size of its requests for ordinary exact
  basis solves is at most ε λ n,
* apart from these requests it uses expected O_ε(n) comparisons.

The procedure need not know |U₃|. It can return winners outside U₃.
It does **not** identify the exact three-row union.

**Consequently**, the following would suffice for expected linear
comparisons on arbitrary matroids. On every input consisting of two
disjoint bases, spend expected linear comparisons choosing a reference
basis and making any other sound decisions. Require, for some absolute
δ > 0,

    max(E|U₃|, E[number of other decisions]) ≥ δ n.

The choice can depend on weights already compared. This combined
condition is open. In a uniform matroid of rank q ≥ 3 every reference
basis gives just the first three labels, so the second option matters.
Ordinary selection handles that example.

**A jump from two to three, in both directions.** Represent two
bases by [I | A] over the rationals, q ≥ 5. The first two columns
of symmetric A are the all-ones vector and (1,2,…,q). The trailing
(q−2)-square block is tI. Choose a nonzero integer t making A
invertible. The leading coefficient of its determinant in degree
q−2 is the leading two-by-two determinant, which is one.
Put every A label before every I label. Within A use increasing
index and within I decreasing index. Take I as the reference.

Every pair release elects exactly the first two A labels, since
the restrictions of those columns to every pair are independent.
On any triple of trailing coordinates the next winner is the
A column of smallest index in the triple. Its restriction is a
nonzero coordinate vector and the other two rows still see two
independent columns. Thus |U₂| = 2 but |U₃| ≥ q−2. In the reversed
dual with complementary reference, the matrix after swapping halves
is [I | −Aᵀ]. Negating the outsider columns and using symmetry
gives exactly the same example. This separates witness sizes for
these references, without claiming hardness for other strategies.

## Why colours help

Colour B independently and uniformly with m colours. For each colour
class Tᵢ, find F(Tᵢ). Once we have these answers, we get **all**
H(Tᵢ) with O(mn) expected further comparisons. Contract F(Tᵢ),
use B − Tᵢ as reference basis and apply the [two-row
algorithm](TABLE_ROUTE.md), including the reference rows as candidates.
Indeed, in each enlarged release F(Tᵢ) still wins, so contracting
those winners gives exactly the remaining answer. See
[pair lifting](PAIR_ENERGY.md).

The union covers U₃. Pick any row of a nonempty witness, use its
colour and add the other at most two rows. This also covers any larger
witness with all but two rows in one class. Thus the theorem holds
even with |U₃| replaced by the **expected size of this union** for
the chosen m.

The ranks of the m problems sum to q. Paying q in recursive size
could consume all progress. Instead, when many colours elect the
same labels, estimate **how many colours elect each label**.
We can recover which colours they were later, for free.

## Estimating a whole family

Fix the colouring and true order. Let cₓ count classes electing x,
and w count labels with cₓ > 0. Independently buy each class answer
with probability 1/L. Guess yₓ equal to L times the number of bought
classes electing x. Before clipping to the possible copy range, this
has mean cₓ and variance (L−1)cₓ. For k = Σ |yₓ−cₓ| after clipping
and any u > 0,

    2u E[k | colours] ≤ u² w + (L−1)q.                         (1)

Use 2u|z| ≤ u²+z² only on the support. Zero counts cost nothing.
Dependence between different labels does no harm. This argument works
for any family with at most one occurrence per label per problem.

[Count repair](../repair/COUNT_REPAIR.md) replaces the family by a single
matroid on N ≤ mn symmetric copies. Its rank on a set Y of copies
is the minimum over label sets A of the sum of original ranks on A
plus the number of copies in Y outside A. Use as many copies of x as
the sum of singleton ranks. The greedy basis takes the first cₓ
copies of x, breaking ties publicly. Guessing the first yₓ therefore
makes exactly k errors. Exact counts determine the original answers
by unweighted enumeration. Every feasible tuple with those counts
has the same total weight as the optimal tuple, and each component
optimum is unique with distinct weights.

Here is the price of correcting the guesses in **recursive size**.
Run [square repair](../repair/SQUARE_REPAIR.md) for h levels and request exact
solves at the leaves. Put D₀ = 2 and Dⱼ₊₁ = Dⱼ². At height j+1
sample at rate 1/(4Dⱼ). Expected leaf volume at height h is at most

    2N/Dₕ + 16(2ʰ−1)k.                                        (2)

At height zero pay N. For D = Dⱼ the expected total child size is
at most N/(2D) + 8Dk and child errors sum to at most 2k. Substitute
in the induction bound. The overhead for fixed m,h is expected
O_{m,h}(n) since each child has at most its parent's size. Choose
m = 2ᵈ and h least with Dₕ ≥ m². Then (2) is at most
2n/m + 64d k. No knowledge of k is required.

## What if the winners hardly repeat?

First buy an independent training projection F(S), each row released
with probability b. Compute H(S). By [cross release](CROSS_RELEASE.md)
with p = 1/m and b ≥ 4p,

    E Σᵢ |F(Tᵢ) − H(S)| ≤ m q p³/b².

Set d = 16t for a positive integer t, b = 2^(−8t), L = 2^(2t),
λ = 2^(−4t). The last bound is q/m. Think of drawing the colours
even if we stop early.

1. If |H(S)| > λ n, return H(S).
2. Otherwise, with probability λ perform the whole colour computation
   above and return the union of its reports and H(S). With the
   remaining probability just return H(S).

Conditional on training and colours this returns in expectation at
least λ times the size of the colour union, even on an early stop.
The extra coin lets us afford a training stop that only finds λ n
winners. It matters when the choice of reference basis is random.

Write A for passing the size test in step 2. Pointwise on A the
support w is at most λ n plus the total misses. Hence

    E[1_A w] ≤ (λ + 1/m)n,
    E[1_A k] ≤ (u(λ + 1/m) + L/u)n/2 ≤ 2·2^(−t)n

by (1) with u = 2^(3t). We bound the expectation with the indicator,
avoiding any assumption about the misses conditional on passing.

To buy any projection of rank r use d [nested half
restrictions](RELEASE_OVERLAP.md#paying-for-the-exact-projection).
The smallest exact request costs at most n/m in expectation. At
each level filter using the solved child, then request an exact
solve on at most 2r expected survivors. Filtering costs expected
O(n) comparisons in total. Thus training costs at most (1/m+2db)n
in expected requested size. The bought colours cost at most
(1+2d)n/L before the extra coin, since their full ranks sum to q ≤ n.
Including (2), the total expected requested size divided by λ n is
at most

    (1/m + 2db)/λ + (1+2d)/L + 2/m + 128d·2^(−t).

This tends to zero. Fix t large enough for ε. The hidden comparison
constant is enormous. This is a comparison reduction only.

## Closing the conditional recursion

Use the [two-basis reduction](PARTIAL_STEP.md) at each step. On a
padded ground of size n = 2q the original remaining size is at most
2n. Set ε = δ/2. Expected requested size is at most half the expected
number of real decisions, and expected local comparisons are at most
a constant times expected decisions. This also works if an additional
sound step gives the required progress on some inputs, provided it
needs no paid calls and we run both steps on the same padded input.

Sum through any finite number of steps, answering requests by a
mathematical oracle. Every nonempty residual has uniformly positive
expected progress. The round finishes almost surely, with expected
total requested size at most half its starting size. Now recursively
implement the requests with fresh coins. Expected total size over
all generations is at most twice the initial size, hence the tree
is finite almost surely. Individual children may be larger than their
parents. Public copy ties and reversed orders require at most one
original comparison per comparison. The auxiliary matroids need not
be minors of the starting instance. A class-specific version would
need to handle them too.

[Lean](../../LinearMatroid/ColourCounts.lean) checks witness coverage, the
second moment and absolute-error inequality for a single count,
the induction step in (2), and the stopping and progress inequalities.
The family reduction, expectation bookkeeping and recursive algorithm
above are written proofs.
