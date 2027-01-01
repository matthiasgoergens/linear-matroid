# How many bits can approximate optimisation save?

[Forcing confident guesses](../repair/POLAR_REPAIR.md) goes beyond the limiting chord bound for posterior variance using three exact requests.

[The variance test on tables](ROW_VARIANCE.md) tracks both tails of pair distance and the exact number of rows left.

The [public table game](PRODUCT_ROWS.md) asks whether predicting a
basis can beat identifying a hidden weight order by even one bit.
We can allow **11.55% wrong membership bits with one bit saved**,
or **16.68% with seven bits saved**. With a sufficiently large
constant saving we can approach the entire
[repair threshold](../repair/REPLAY_LIMIT.md). The number of bits
to save is independent of the comparisons-per-label constant L.

The same argument raises the variance cutoff in the
[posterior criterion](POSTERIOR.md) from n/192 to 0.1155 n.
For the latter result we need neither a table nor repeated blocks.

## Statement

Write D = (5−√13)/8. For integer k ≥ 2 put

    fₖ(x) = E min(Y,k−Y)/k,     Y ~ Binomial(k,x),
    Rₖ = fₖ(D/2) + [fₖ(1/2)−fₖ(D/2)] D/(1−D).

On k independent rows from the same distribution, fₖ is the expected
fraction of errors at one label when allowed to see all the correct
answers and choose a single common prediction. Here x is the smaller
of the two bit probabilities. In particular f₂(x) = x(1−x).

Suppose expected linear comparisons fail. Fix any L, projection
fraction ε and k as in the [table construction](PRODUCT_ROWS.md),
and any 0 ≤ z < Rₖ. There are tables with all the same block and
projection promises for which, simultaneously for all d ≤ Ln
and list sizes m ≤ 2^(γn),

    Pr[some mask has ≤ zn wrong bits] ≤ (k−1)m 2^(d−Ln) + 2^(−cn).     (1)

Here γ,c > 0 may depend on the fixed parameters. The row count
is 2^(Ln). In particular these are sufficient targets for proving
linearity, using one guess and depth Ln minus the indicated saving.

| k | Bits saved | Allowed error fraction | Success to beat by 1/n |
|---:|---:|---:|---:|
| 2 | 1 | 0.1155 | 1/2 |
| 4 | 2 | 0.1337 | 3/4 |
| 8 | 3 | 0.1453 | 7/8 |
| 16 | 4 | 0.1535 | 15/16 |
| 32 | 5 | 0.1595 | 31/32 |
| 64 | 6 | 0.1638 | 63/64 |
| 128 | 7 | 0.1668 | 127/128 |
| 256 | 8 | 0.1690 | 255/256 |

One extra bit saved allows success just above 1/2 throughout. These
targets must hold for one L on every sufficiently large promised
table. Conversely an exact linear solver meets each fixed target for
a sufficiently large L by truncation. Since min(x,1−x) is 1-Lipschitz,
sampling standard deviation gives Rₖ ≥ D−1/(2√k). No claim of a
sharp cutoff is intended.

## The posterior on a hard block

Use the [local record](LOCAL_RECORD.md) with parameters d₀ < D and
η > 0 such that d₀ + η/4 < D. Its proof is unchanged. The comparison
price a tends to zero under failure of linearity by the updated
repair theorem. For an experiment of mean cost C on this b-label
prior let xᵢ be the minority probability at its leaf. Put l=d₀/(2+η).
Two simultaneous bounds are

    E Σ xᵢ ≥ d₀ b − aC,
    E Σ (l−xᵢ)₊ ≤ aC/(2+η).

The first follows by predicting every bit by majority. For the second
report and force only majorities with xᵢ < l, using inequality (1)
of the local record. The choice can depend on the entire transcript.

The function fₖ is concave, increasing on [0,1/2] and 1-Lipschitz.
Indeed it is the binomial average of the concave tent function on
the grid i/k. Differentiating the binomial sum once gives k times
the binomial average of the first differences on k−1 trials, bounded
in absolute value by one. Twice gives k(k−1) times the average of
nonpositive second differences. Symmetry gives monotonicity.

Let g be the affine chord through l and 1/2, of slope in [0,1].
For x below l, Lipschitz continuity gives fₖ(x) ≥ g(x)−(l−x).
On the rest of the interval concavity suffices. Thus

    E Σ fₖ(xᵢ) + 2aC ≥ b g(d₀).                                (2)

Taking d₀ up to D and η down to zero gives g(d₀) → Rₖ.
Already d₀ = 0.1743 and η = 0.00001 give g(d₀) strictly above
each tabulated allowance by the finite binomial sum.

**Consequence for the posterior conjecture.** Already at the root
for k=2 the total variance is at least b g(d₀), with limiting bound
D(3/4−D/2) b. Fix the parameters so g(d₀) > 0.1155. The local record
also bounds expected squared marginal movement by aC/η for every
experiment, with a/η tending to zero. Hence it suffices to find
constant gain per comparison only on priors above this variance
cutoff. One can further insist that every minority probability is
at least l, for example 0.087, by the second bound at C=0. Necessity
still follows from solving exactly.

## Direct product for the conditional statistic

Choose a fixed positive margin between z and g(d₀). Perform the
common subsequence removal of [the block proof](PRODUCT_ROWS.md#a-single-hard-block-with-diffuse-orders)
for the desired ε,L. Its removed mass ρ tends to zero. On the
retained law Q, the infimum over trees of

    E[Σ fₖ(xᵢ) + 2a comparisons]

is still at least b(g(d₀)−o(1)). Here xᵢ must be recomputed under Q.
To see this, the unnormalised leaf contribution for one bit with
masses u,v is (u+v) fₖ(u/(u+v)), zero at zero mass. Adding mass h
changes it by at most 2h by boundedness and Lipschitz continuity.
Thus switching from Q to the mixture (1−ρ)Q + ρ Q_removed raises
the expected terminal sum by at most 2ρb. For the comparison term,
cap any competing tree of charge at most b at ⌈b/(a√ρ)⌉ comparisons
when ρ > 0. Truncation increases the terminal sum in expectation
by at most b√ρ by Markov, and the removed part adds O(b√ρ) charge.
Extend missing branches by stopping. This proves the claim by (2).

Freeze the block with this lower bound strictly above (z+3s)b for
some s > 0 and 2aL < s. Deal independent copies as before. At any
fixed cell of positive mass, the posterior is a product over blocks.
Write F for the sum of fₖ of the conditional minority probabilities
over all labels. For every depth-Ln tree,

    Pr[F < (z+s)n at the terminal cell] ≤ 2^(−κn)

for some κ > 0. Apply the same [discounted product proof](SHUFFLED_LIST.md#knowing-the-counts-cannot-lower-the-asymptotic-price)
to charge F + 2a comparisons. Its terminal value is a function of
the cell, additive across blocks, so the exponential terminal reward
still factors. Conditioning is on the path under the product law,
before sampling the table. The uniform statement therefore applies
to every pruning of every table-dependent tree.

Call a cell bad if F < (z+s)n. At any other cell draw k independent
conditional rows. The minimum average Hamming error of a common mask
on these rows has expectation F by coordinatewise majority. It is a
sum of independent block terms in [0,b]. By Hoeffding the probability
that one mask covers all k at radius zn is at most exp(−2s²n/b).
The probability that a fixed mask covers one row is at most
exp(−2s²n/(bk)), since its k-th power is at most the former bound.

## From row groups to arbitrary adaptive trees

Use the [same table sampling and pruning](PRODUCT_ROWS.md#make-the-bound-uniform-over-table-dependent-trees).
Put M = 2^⌊γn⌋, choosing γ so small that M⁴ < 2^(Ln), each of the
two conditional probabilities above is ≤ M^(−12k), and γ < κ/2.
As before, all cells with u ≥ M² table rows satisfy u/K ≤ 2 P(cell)
with high probability, K = 2^(Ln). Large nonbad cells with u ≥ M⁴
have at most u/M² hits per mask simultaneously.

For M² ≤ u < M⁴ in a nonbad cell, consider disjoint groups of k
indices, each group covered by its own mask of radius zn. Conditional
on which indices land here the draws are independent. The chance
there exist j = ⌈u/M⌉ such groups is bounded by

    u^(kj) M^(−12kj) ≤ M^(−8kj).

This survives the union bound over all cells. Remove all indices of
a maximal disjoint family at each intermediate stop, losing at most
ku/M rows there. Every mask now covers at most k−1 of the remaining
rows even when chosen separately at each leaf of an arbitrary suffix.
This gives (1) by counting leaves. Jumps, bad stops and large leaves
cost at most 2Ln/M² + 2·2^(−κn) + 1/M as before.

[Lean](../../LinearMatroid/GroupRows.lean) checks the variance chord
and price inequality for pairs, and the arbitrary-group suffix count
after exceptional rows have been removed. The general binomial chord,
prior transfer, concentration and asymptotic statements are written
arguments.
