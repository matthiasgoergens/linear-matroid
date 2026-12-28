# One proposed group and any two more rows

[Adaptive release lists](ACTIVE_RELEASE.md) charge only active rows across all parents and cover unions of any fixed number of overlapping groups.

[Peeling row links](LINK_PEEL.md) constructs a linear list from one cheap set, with a computable rank bound on the missed late winners.

Suppose we can suggest O(n) pairs of reference rows, perhaps after
some comparisons. A four-row witness is covered if **any one** of
its six pairs was suggested. There is no bound on how many pairs
touch a single row. We can afford to try these suggestions against
all possible remaining pairs, provided we only ask for a profitable
partial answer.

Here and below minimise with strict tie breaking. For a basis B of
q rows in an n-label matroid let F(T) be the free minimum basis
after contracting B − T, with all remaining labels competing.
It grows with T and has size |T|. Every free winner wins globally.

## A more general reduction

Supply a list of nonempty groups Gⱼ ⊆ B with Σⱼ |Gⱼ|² ≤ Cn.
Groups can overlap. Let

    V = ⋃_{j, |J| ≤ 2} F(Gⱼ ∪ J).

For every fixed C and ε > 0 there is a constant λ > 0 and a
randomised procedure certifying only true winners, with

* at least λ |V| expected distinct reports on every order,
* at most ε λ n expected total size of ordinary exact solver calls,
* expected O_{C,ε}(n) other comparisons.

The reports can include other winners. This does not compute V
exactly. One can also include F(Gⱼ ∪ Dₖ) for **all** pairs of
indices from the first list and another list with Σₖ |Dₖ|² ≤ Cn.

As in [colour counts](COLOUR_COUNTS.md#closing-the-conditional-recursion),
it suffices for general expected linear comparisons to have a cheap
strategy with E|V| ≥ δn on every two-base input for some fixed
δ > 0. One may add the progress of other linear-cost certificate
procedures. Use ε small compared with δ, then implement all calls
recursively. We do not know such a universal strategy.

## Why it suffices to train on one extra group

For a set A of group indices write R(A) = ⋃_{j ∈ A} Gⱼ.
Independently train on indices S at rate b, solving F(R(S)) once.
Compute the pool

    P = F(R(S)) ∪ ⋃ⱼ F(R(S) ∪ Gⱼ).

This costs expected O_C(n) additional comparisons. In each problem
use the training basis as prediction, completing it structurally to
a basis. Its known elements persist, leaving at most |Gⱼ| errors.
Apply [batch correction](../batches/BATCH_CORRECTION.md) once.

Independently colour the **indices** uniformly with m colours.
Write Aᵢ for the indices of colour i. For p = 1/m and b ≥ 4p,

    E Σᵢ |F(R(Aᵢ)) − P| ≤ Cn/(mb).                             (1)

Fix i and condition on Z = S ∪ Aᵢ. The test Aᵢ is a product
sample of Z at bias α = p/u, where u = b+p−bp. The training
indices include Z − Aᵢ. A possible missed winner x lies in F(R(Z)).
Consider all A ⊆ Z for which x wins on R(A) and fails on R(Z − A)
even with any one extra group from Z. Any two such sets A and A'
share at least two **indices**. Otherwise R(A) lies in R(Z − A')
plus at most one group, contradicting monotonicity. This argument
works even with duplicate groups.

The biased measure is at most α². Append a fresh independent bit
and require it to be one. We now have a three-intersecting family
of measure α times the original. Apply the [cube bound](CROSS_RELEASE.md#where-the-cube-comes-from)
since α ≤ 1/4. Summing gives at most
m α² E|R(Z)| ≤ m α² u Cn ≤ Cn/(mb), proving (1).

## The accounting

Take an integer t ≥ 1 and set

    d = 16t,   m = 2^d,   b = 2^(−8t),
    L = 2^(2t),   λ = 2^(−4t).

If |P| > λn return P. Otherwise, with probability λ, solve all
colour problems as below. Always keep P. Given F(R(Aᵢ)), contract
these known winners and use B − R(Aᵢ) as the remaining basis.
The [pair search](PAIR_ENERGY.md#getting-the-reports) supplies every
winner from adding up to two rows to that colour. Batch correction
also handles all Dₖ additions, just as for training. There are m
colours, a constant. Each Gⱼ is contained in its colour release,
so the union covers V. The early stop alone pays λ|V|.

For clarity, the remaining estimates account for overlap. Write
w for the number of distinct colour winners and A for passing
the pool size test. By (1),

    E[1_A w] ≤ (λ + C/(mb))n,    Σᵢ |R(Aᵢ)| ≤ Cn.

Buy each colour independently with probability 1/L, predicting
each label's total win count by L times its bought count, clipped
to the allowed range. With k total absolute error and v = 2^(3t),
the [count variance bound](COLOUR_COUNTS.md#estimating-a-whole-family)
gives

    2 E[1_A k] ≤ (v(λ + C/(mb)) + LC/v)n = O_C(2^(−t)n).

These expectations omit the λ continuation coin. Counts determine
the full table by strict optimality. As in the linked proof, square
repair on at most mn copies costs at most 2n/m + 64d k in expected
exact call size. The d nested half restrictions for a rank-r
purchase cost at most n/m + 2dr in expected call size. Training
rank has expectation at most bCn. Hence the whole expected call
size divided by λn is at most

    (1/m + 2dbC)/λ + (1 + 2dC)/L + 2/m + O_C(d 2^(−t)).

Choose t large enough. All uses of the lists are after fixing them,
with fresh coins. The lists can depend on earlier comparisons.

## Many alternative witnesses need no proposed pairs

Include the singletons as groups. For y in the union U₄ of releases
of at most four rows, form a graph on B with every pair contained
in any four-row release winning y. Write eᵧ for its number of edges.
When q ≥ 4 every smaller witness extends to four rows.

For independent singleton colours a monochromatic edge suffices.
Its colour releases both endpoints, leaving at most two rows to
add. The number Z of monochromatic edges has mean eᵧ/m and variance
at most its mean. Even edges sharing one vertex have independent
indicators, by conditioning on that vertex's colour. Thus

    Pr[Z > 0] ≥ (E Z)² / E Z² ≥ eᵧ/(m + eᵧ).

Consequently the same procedure guarantees expected reports at
least λ Σᵧ eᵧ/(m+eᵧ). With a public pair list as well, use 1 in
place of this fraction whenever a proposed edge is present. Both
bounds hold together by conditioning on the colouring before the
continuation coin. The training estimate still uses its unconditional
law.

In particular if on every two-base input a linear fraction of
labels have unboundedly many alternatives (a uniform lower bound
on eᵧ tending to infinity with n), a fixed m suffices. Small sizes
can be sorted. The remaining difficulty for this approach is a
large population with few witness pairs per winner whose locations
are hard to predict, or winners requiring larger releases.

## A separation even with one suggested pair

Take coordinate rows 1 through q over the rationals, q ≥ 4. Put
three columns first with entries 1, i, i² at row i. Next put
copies of coordinates 4 through q, then the original rows.
The outsiders form a basis by the first three rows' Vandermonde
determinant. On every release of at most three rows the first
columns fill the rank. Thus U₃ has just three labels.

Suggest only {1,2}. Adding {3,i} for each i ≥ 4 elects the copy
of i since the three columns remain independent on rows 1,2,3.
The one group covers the entire optimum. This separates the
witness criteria at the given reference, without asserting that
optimisation on these orders is difficult.

[Lean](../../LinearMatroid/GroupColours.lean) proves group coverage
and the conditional square bound for arbitrary monotone events
on unions of overlapping groups. The cost and recursion arguments
and the graph estimate above are written proofs.
[Small checks](../../scripts/check_group_colours.py) enumerate test
masks and colourings on 100 binary inputs with repeated groups.
