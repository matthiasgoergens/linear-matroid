# One projection predicts many smaller ones

[Imperfect projections](PROFILE_DISTANCE.md) cost one interval
exception per missing winner. A two-copy scan proves the bound
simultaneously for all upward closed interval families, even those
chosen after seeing the merged basis.

**[Local projections](LOCAL_RELEASE.md).** For sufficiently many random
colours, all projected answers together cost expected linear overhead
plus ordinary solves on minors of total size at most twice the rank.
A shared repair allows repeated keys and arbitrary predictions.

Fix any rank-q matroid on n labels, any reference basis B and any
strict weight order. Release T ⊆ B by contracting B − T and keeping
all other elements available. Write F(T) for the greedy winners,
excluding the contractions. They number |T| and only increase as T
grows. In particular they all belong to the global optimum.

From one training answer F(S) we can compute the certified pool

    H(S) = ⋃_{|J|≤2} F(S ∪ J)

in expected O(n) further comparisons. Contract F(S) and apply the
[two-row algorithm](TABLE_ROUTE.md) to the basis B − S, including
its own rows as candidates. See [pair energy](PAIR_ENERGY.md) for
the lifting argument and a different result for equal sampling rates.

**Theorem.** Fix the union R of training and test rows. Give each
row in R to the test independently with probability α ≤ 1/4, and
give the rest to training. Training may also include any test rows.
Then for every x,

    Pr[x ∈ F(T) − H(S) | R] ≤ α³.

Thus at α = 1/4, one training solve plus one pair search covers at
least **15/16 of the expected number of test winners**. The two
sample sizes can fluctuate. This is a ratio of expectations.

For independently sampled training and test sets at rates b and p,
put u = b+p−bp. Conditional on their union, test bits have bias
α = p/u. Summing over just the |R| labels of F(R) gives, when u ≥ 4p,

    E |F(T) − H(S)| ≤ q p³/u² ≤ q p³/b².                       (1)

No second training solve is needed. In particular, for test sets
T₁,…,Tₘ each distributed as a p-sample independently of training,
the expected **total** misses are at most m q p³/b². The tests
can be dependent on one another, as in a uniform random colouring
of the rows into m classes with p = 1/m.

## Where the cube comes from

Fix x and R. Collect all sets A ⊆ R for which

    x ∈ F(A) and x ∉ H(R − A).

Any two such sets A,C share at least three rows. Otherwise
A ⊆ (R − C) ∪ (A ∩ C) shows that x is reported from the complement
of C using at most two extra releases. This includes A=C.
Training on extra rows can only reduce misses.

The biased intersection theorem gives measure at most α³ to such
a family for α ≤ 1/4. See [Filmus's account of the biased
Ahlswede–Khachatrian theorem](https://yuvalfilmus.cs.technion.ac.il/Papers/AK-extract.pdf)
for background and attribution. We give a direct spectral proof
below and formalise this case in Lean. More generally the same
argument with up to k extra rows gives exponent k+1 for bias at most
1/(k+2), using the general intersection theorem. The comparison
cost of computing that pool for k > 2 is a separate question.

**Sharp per-label examples.** In a rank-three uniform matroid with
three cheaper outsiders, the third outsider is missed exactly when
all three rows go to the test, for disjoint training and test covering
the basis. At rank five with five cheaper outsiders, the fourth is
missed exactly when at least four rows go to the test. Its probability
is 5α⁴ − 4α⁵. Subtracting α³ gives α³(4α−1)(1−α), positive throughout
1/4 < α < 1. These examples concern one label. They do not show
tightness of the sum.

## Paying for all the test solves

Here is a way to charge for errors once across a whole family. Let U
be any pool of W labels. Take any number of matroids on the same n
keys with the same order, for example the test contractions (retaining
contracted elements as loops). Write K for the **sum** of the numbers
of true greedy winners outside U across problems. For any integer d ≥ 0 we can
compute **every separate answer** in expected

    O(n + dW + (W + n/2^d + dK) log(2+n))                       (2)

comparisons. No estimate of K is needed. The expectation here uses
fresh filtering coins after fixing the family and U.

Sort U once. Take d successive independent half restrictions of the
remaining keys, always keeping U. Sort the outsiders at the bottom
and insert them into the sorted pool by binary search. Greedy now
solves all restrictions for free. Working upwards, apply the
[shared filter](BATCH_REPAIR.md#one-filter-for-an-arbitrary-family-of-matroids)
to the next level. Retain U automatically. For each outsider keep it
if in some problem it raises rank over the cheaper sampled prefix.
One shared maximum per outsider suffices, over the union of the
supports in sampled bases. An unspanned outsider passes immediately.
Sort the retained outsiders and insert into the pool as before.

For a single problem the number of winning outsiders at any level
is no larger than at the top, because pool winners survive restriction
and rank cannot increase. The union of winning outsiders can grow under restriction.
Indeed different problems can replace the same missing winner by
different labels. This explains why we charge the sum, which (1) controls.

Condition on a parent restriction. Each outsider passes independently
of its own coin in the sense that changing that bit does not change
its test result. Sampled passes are precisely the union of sampled
outsider winners. Thus at most 2K outsiders pass in expectation.
The expected total sizes of the parent restrictions are O(n+dW).
Charging O(log(2+n)) per key sorted or inserted proves (2).
All support calculations and processing the ordered lists are free
in the comparison model.

### An explicit tradeoff for arbitrary matroids

Let L = max(2, floor(log₂ n)+1), d = ceil(log₂ L), D = Ld.
Take b = 1/D, and m = D ceil(√D) random colour classes. For
sufficiently large n, p = 1/m satisfies u ≥ 4p. Small n can be
handled by sorting. Then

* Solve the training projection by (2) with empty pool and expected
  K = q/D. This costs expected O(n) comparisons.
* Compute H(S) by the linear pair search. Write W = |H(S)|.
* Use it as U in (2) for all m test projections. Their expected
  total misses are at most q D²/m² ≤ q/D by (1).

The total expected cost including training is **O(n + E[W] log(2+n))**.
Alternatively stop before sorting U whenever W > n/L. This gives an
unconditional expected O(n) comparison algorithm returning either

* more than n/L certified global winners, or
* all m exact projected answers for the random colouring.

On the second branch the colouring need not be resampled. The stopping
test depends only on training. For the cost calculation simply charge
the nonnegative miss term on every run. The pool remains available
on either branch.

For example, with a uniform matroid and every outsider cheaper than
every row, assuming at least q outsiders, W ≤ |S|+2. Here the bound
pays for the complete batch. On disjoint parallel pairs W = q so
the early exit already recovers all winners. In general, n/L
certificates do not suffice for a constant fraction, and even all
the test answers can overlap heavily. These are the remaining gaps
to a general linear comparison algorithm.

## A spectral proof of the biased bound

Put w = α/(1−α) ≤ 1/3. Give a word with j ones mass w^j.
Let f be the indicator of a three-intersecting family on N bits,
M its unnormalised mass and Z = (1+w)^N the total mass. The following
is the kernel argument implemented in Lean.

For a sequence l define a bilinear form K(l,f,g) recursively. At
dimension zero return l(0)fg. Otherwise, with f₀,f₁ the two sections,
put A f = f₀+w f₁ and D f = f₀−f₁, similarly for g. Write E for
the forward shift on sequences. Recurse in one fewer dimension by

    K(l,f,g) = K(l,A f,A g) + w K(E l,D f,D g).

If every l(j) ≥ −c, then

    K(l,f,f) ≥ (l(0)+c) M² − c Z ∑ₓ w^|x| f(x)².

Indeed adding the constant sequence c makes every leaf term
nonnegative. The all-A term alone gives (l(0)+c) M². The constant
sequence contributes the subtracted term by the identity
(A f)² + w(D f)² = (1+w)(f₀² + w f₁²).

Expanding the recursion in sections, the coefficient operators on l
for bit pairs 00, 01, 10, 11 are respectively

    1+wE,    w(1−E),    w(1−E),    w(w+E).

They commute. Thus if (w+E)³ l = 0, every pair of words in the
family contributes zero, so K(l,f,f) = 0.

Choose

    l(j) = (−w)^j [(j−1)(j−2) + 2w(j−1)(j−3) + w²(j−2)(j−3)] / 2.

The cubic operator vanishes by third differences. We have
l(0) = 1+3w+3w², l(1)=l(2)=l(3)=−w³ and l(4) ≥ 0.
For j=5 the bracket is at most 18, so |l(5)| ≤ w³.
For j ≥ 5 the bracket grows by at most a factor three at the next
step, by expanding in j−5. Thus l is bounded below by −w³.
The spectral inequality now gives (1+w)³ M² ≤ w³ Z M because f
is Boolean. This is the desired M/Z ≤ α³, including M = 0.

## Checks

[CrossEigen.lean](../../LinearMatroid/CrossEigen.lean) proves the sequence
bounds. [CrossKernel.lean](../../LinearMatroid/CrossKernel.lean) proves the
biased intersection inequality. [CrossRelease.lean](../../LinearMatroid/CrossRelease.lean)
connects it to rank tests. The theorem `CrossRelease.cube` proves the
per-label conditional bound at rational odds, with the false bits
used as training. Extra training follows by monotonicity. The extension
to real biases follows by continuity of finite sums. The averaging,
batched algorithm and comparison charges are written proofs.

Run `python3 -B scripts/check_cross_release.py` for the conditional families
and sharpness checks, and `python3 -B scripts/check_cross_pool.py` for the
[batch prototype](../../scripts/cross_release.py) against direct greedy. Scans
stand in for the shared extrema oracles in these tests.
