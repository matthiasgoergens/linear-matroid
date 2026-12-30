# How much does narrowing the list teach us about the basis?

Suppose the prices follow a uniformly chosen row of a public table
of K distinct orders. The matroid is known. Let p be the vector of
probabilities of membership in the minimum basis and put

    V = Σ pᵢ(1−pᵢ).

Follow any deterministic comparison tree. At the reached leaf let u
be the number of remaining rows and q the new membership probabilities.
All probabilities here are computable for free. For example with two
rows left, each label has probability zero, half or one.

**Dichotomy.** If universal Las Vegas linear comparisons fail, then
for every positive integer L there are arbitrarily large n with tables
of K = 2^(Ln) orders, V ≥ 0.11n, on which **every** tree of depth at
most Ln satisfies

    E | ‖q−p‖² − V/u | = o(n).                                  (1)

The error divided by n tends to zero uniformly in the tree along the
sequence. The tree can depend on the whole table. We can also require
that the order on any fixed positive fraction of the labels identifies
the row (choose the fraction before constructing the sequence).

In particular the fraction of initial variance explained is

    E ‖q−p‖² / V = number of occupied leaves / K + o(1).

Each occupied leaf contributes 1/K to E[1/u]. The right side without
the error is precisely the best probability of guessing the row at the
end. The absolute value **inside** (1) prevents cancellation across
leaves. It gives no conditional guarantee on a rare leaf size.

**Decision test.** It suffices to give one L and δ > 0 such that
on every sufficiently large such table with V ≥ 0.11n some tree
of depth at most Ln makes the left side of (1) at least δn.
Either sign of the discrepancy works. Conversely a universal solver
of expected cost Cn achieves this for large enough L. Stop it at
floor(Ln/2), treating unfinished runs as failures. Fix coins to make
the failure probability at most 0.01 under the table. On completed
leaves the answer is certain, so E Σ qᵢ(1−qᵢ) ≤ 0.01n/4. By total
variance E ‖q−p‖² ≥ V−0.0025n, while E[V/u] ≤ V 2^(−Ln/2).
This also shows why constructions satisfying (1) for unbounded L
would disprove linearity. This is a uniform asymptotic test, with
no known finite size cutoff.

## Proof of the hard tables

We adapt [grouped rows](GROUP_ROWS.md) by keeping both tails of
pair distance and tracking the actual initial variance. Fix L and
a small constant tolerance s > 0. All bounds below are for fixed s.
The block size b may depend on s, L and the projection fraction.

**Choose one block.** Use the [local record](GROUP_ROWS.md#the-posterior-on-a-hard-block)
with price tending to zero. Its initial variance exceeds 0.1155b.
Expected terminal variance plus λ times expected comparisons is at
least initial variance for every tree, with λ tending to zero, by
the squared movement bound. Perform the same common subsequence
removal as in [product rows](PRODUCT_ROWS.md#a-single-hard-block-with-diffuse-orders).
For the retained law Q write vb for its initial variance. We may
ensure v > 0.115, λL < s/4, and

    E_Q[terminal variance + λ comparisons] ≥ (v−s/4)b.

Indeed removing mass ρ changes initial variance by at most ρb by
coordinatewise Lipschitz continuity. For a tree of mean charge at
most b on Q cap it at ceil(b/(λ√ρ)) comparisons when ρ > 0.
Truncation raises expected variance by at most b√ρ. Under the original
law the mixed leaf variances increase by at most ρb in total over
the retained contribution (use the retained conditional means as
squared-error predictors, arbitrary on missing leaves). The extra
comparison charge is at most ρ(b/√ρ + λ). Take ρ sufficiently small.

**Before sampling.** Freeze this block and take r independent copies
in disjoint public price intervals, n = rb. Call the product law P.
A cell specifies a conjunction of comparison results. Conditional
on a positive-mass cell the blocks are independent. Write F for the
sum of conditional membership variances. At the root F = vn. For
every tree of depth at most Ln,

    Pr_P[ |F at the leaf − vn| > sn ] ≤ 2^(−κn)

for some κ > 0 and large r. For the lower tail apply the
[discounted product argument](SHUFFLED_LIST.md#knowing-the-counts-cannot-lower-the-asymptotic-price)
to terminal variance plus λ times comparisons. Its mean on one block
is at least (v−s/4)b and on the low event the total charge is below
(v−3s/4)n. The upper tail uses the same argument on b/4 minus
terminal variance per block, with zero comparison charge. Its mean
is at least (1/4−v)b by total variance. Both terminal charges are
additive functions of the path cells and each informative question
acts on just one block. Thus the product proof applies even to
adaptive interleaving. Call cells outside this band bad.

In a good cell the Hamming distance of the two basis masks of
independent conditional draws has mean 2F. It is a sum of independent
terms in [0,b]. Except with probability exponentially small in n,
half this distance differs from vn by at most 2sn, by Hoeffding.

**Sample the table.** Draw K independent rows from P. As in
[product rows](PRODUCT_ROWS.md#amplify-before-revealing-the-table),
the common subsequence removal ensures distinctness and the required
projection property with high probability. Set M = 2^floor(γn) with
γ positive so small that M⁴ < K and the pair exception probability
is at most M^(−12). With high probability all the following hold
simultaneously over at most 3^(n²) cells, writing u for sample count.

* If u ≥ M² then u/K ≤ 2P(cell), by the binomial upper tail.
* If u ≥ M⁴ then each empirical membership frequency differs by at
  most s from the conditional frequency. Conditional on the indices
  in the cell the draws there are independent. Apply Hoeffding and
  a union bound over labels. Thus empirical variance differs from F
  by at most sn, including at the root.
* In every good cell with M² ≤ u < M⁴ there are fewer than
  j = ceil(u/M) disjoint exceptional pairs. The conditional probability
  of j such pairs is at most u^(2j) M^(−12j) ≤ M^(−4j).
  Removing the endpoints of a maximal matching leaves all remaining
  distinct pairs within the distance band, at cost at most 2u/M rows.

**Follow any tree.** First stop below M⁴ rows or at a leaf, whichever
comes first. Stops below M² have total table probability at most
2Ln/M² by charging each possible jump to its parent. Other bad stops
have probability at most 2·2^(−κn) by the first test and the product
bound on the pruned tree. At large good leaves the empirical variance
is within 2sn of vn. At intermediate good stops restore the entire
suffix. In a final leaf of size u with e removed rows let W be its
empirical variance. W is the average half Hamming distance of two
rows sampled with replacement. There are u(u−1) ordered off-diagonal
pairs and at most 2ue involving removed rows. Hence

    | W − (1−1/u)vn | ≤ 2sn + ne/u.

Weighting by u/K and summing, the e terms cost at most 2n/M.
Thus E |W − (1−1/u)vn| ≤ 2sn + o(n), also absorbing the negligible
diagonal correction at large leaves.

**Centre at the table mean.** For a single draw X of the basis mask
under P, its squared distance from the product mean has expectation
vn and is a sum of independent bounded block terms. The expected
absolute deviation is at most b√r. By Markov we can require the
table average absolute deviation to be ≤ sn as well. Replacing the
product mean by the table mean p costs at most 2sn per row by the
root frequency test. In each leaf the average of ‖X−p‖² is exactly
W + ‖q−p‖². Together with |V−vn| ≤ sn this gives (1) with right side
6sn + o(n). Take s tending to zero along sufficiently large tables.

[Lean](../../LinearMatroid/RowVariance.lean) checks the disagreement
identity, both exceptional-pair inequalities and aggregation of a
one-sided loss over an adaptive tree. The probabilistic construction
and asymptotic decision test are written proofs.
