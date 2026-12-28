# Why one set of Gaussian mask prices pays for every scale

The [perfect pairing theorem](FULL_PAIRS.md) loses a factor
O(log^(3/2) d). Could we get O(√log d) by choosing the price
variances more intelligently, perhaps correlating the prices?

**Within the following proof method the whole loss is necessary.**
Even on connected matroids where the true assignment cost is at most
the average slack, every optimal dual needs the full factor in the
variance comparison. The obstruction concerns the proof method only.

## What the lower bound allows

Fix complementary bases X,Y of size d, a list of N masks with
uniform probabilities, separation metric D, mask slacks
sᵢ = 2r(Aᵢ) − |Aᵢ| and mean slack S. Let h be any 1-Lipschitz
potential attaining the minimum perfect assignment cost W as
Σ_X h − Σ_Y h.

Choose arbitrary vectors vᵢ in a Euclidean space and label vectors
bₑ of norm at most ε. Write σᵢ = ‖vᵢ‖. Require

    ‖zₑ − z_f‖ ≥ |h(e) − h(f)|,     zₑ = bₑ + Σ_{i:e∈Aᵢ} vᵢ.

These vectors encode the coefficients of common independent standard
normals. Thus the squared norm on the left is the difference variance.
Combining copies of a mask into one vector only decreases the sum of
their standard deviations. We even allow the label noise to correlate
with everything else.

**Theorem.** There are arbitrarily large instances with W ≤ S for which

    Σᵢ sᵢ σᵢ + d ε ≥ Ω(log^(3/2) d) S.

It suffices to impose the variance test just on the d edges of the
unique cheapest assignment. In particular this applies at the first
regular step of the stopped-price proof after scaling by √T. That
proof funds each copy with a constant times its standard deviation
and pays for uniform label noise. The last section extends the bound
to separate budgets per label when all differences are tested. Newly
constructed masks and other stochastic comparisons remain open.

## The instance

Take N = 2^L for large L divisible by four. For each
j = 3,…,L/2 put t = 2^(−j) and create N⁸/t private pairs (x,y),
with x in X and y in Y. Thus d = Θ(N^(17/2)). For each pair
and mask independently, choose a fair membership bit for y and
flip it with probability t to get the bit for x. Write Rᵢ for
the x bit minus the y bit in this row. It is zero with probability
1−t and otherwise a fair sign.

Use the matroid allowing sets of size at most d with at most one
doubled pair. This is the rank-d truncation of the one-step elongation
of the parallel-pair matroid. Equivalently, its rank on a set meeting
q pairs is min(d, |A|, q+1). For augmentation, if the smaller set
already doubles a pair the larger set meets more pairs. Otherwise
any new element works. The matroid is connected since any two full
pairs form a circuit. Both shores are bases. Every mask's slack lies
between its number of split pairs and that number plus two, by the
rank formula.

Fix an outcome with the following properties.

1. Each mask splits Θ(L N⁸) pairs. Hence every sᵢ is Θ(S).
2. Each private distance lies in [t/2, 2t]. All distances across
   different rows exceed 1/3.
3. At each scale and for every set H of at most L/(8t) mask indices,
   average over the rows at this scale vanishing on H. There is at
   least one such row, and for **all** vectors outside H,

       average ‖Σ_{i outside H} Rᵢ vᵢ‖² ≤ 3t Σ_{i outside H} σᵢ².

For existence, the first two properties follow with high probability
by Chernoff bounds and a union bound over polynomially many events.
For the third, a row survives with probability at least
exp(−2t|H|) ≥ 1/N. Except with probability exp(−Ω(N⁷)) at least
N⁷/2 rows survive for fixed H and scale. Conditional on their
identities the remaining coordinates are still independent with
mean zero and second moment t. By Hoeffding, each empirical second
moment matrix entry differs from its expectation by at most t/N
except with probability at most 2 exp(−Ω(N⁴)), since t ≥ N^(−1/2).
This permits a union bound over all 2^N choices of H, all entries
and all scales. The error in the quadratic form is at most
(t/N)(Σ σᵢ)² ≤ t Σ σᵢ², proving property 3 with room to spare.

The private assignment uniquely minimises cost, as each x strictly
prefers its partner. Its cost is the mean split count, hence W ≤ S.
For example h(y)=0 and h(x)=D(x,y) works. Every optimal potential
has h(x)−h(y)=D(x,y) on every private pair by summing the inequalities.

## Charging a scale

If ε ≥ N^(−1/4)/8, the term d ε alone suffices since S = Θ(L N⁸).
Otherwise consider just j = 3,…,L/4. Each row at this scale needs

    ‖Σᵢ Rᵢ vᵢ‖ ≥ t/2 − 2ε ≥ t/4.

Put u = t/√L and let H consist of the σᵢ at least u. Charge each
mask the smaller of u and σᵢ²/u. If |H| > L/(8t), heavy masks alone
pay at least √L/8. Otherwise property 3 gives

    t²/16 ≤ 3t Σ_{i outside H} σᵢ²,

so light masks pay at least √L/48. Either way the charge is Ω(√L).

For fixed x = σᵢ the sum of min(u,x²/u) over all these dyadic
thresholds is at most 4x. On either side of x the terms decrease
geometrically away from x. Summing over Θ(L) scales therefore forces
Σ σᵢ = Ω(L^(3/2)). Since all slacks are comparable, this proves
the theorem.

[Lean](../../LinearMatroid/ScaleBarrier.lean) verifies the last
accounting step over rationals with the per-scale charge normalised
to one. Its telescoping potential is 2u below x and 4x−2x²/u above
x. The probabilistic construction and matroid argument are written
proofs.

## Even with individual noise budgets

On the original instance one can simply give each x coefficient
D(x,y) and each y zero, paying W in total. Yet the lower bound
survives **individually priced noise** on a larger instance if we
require the full comparison of differences.

For each original label e add N² new private pairs, one member per
shore, both with exactly e's mask membership. Use the same matroid
rule on all the pairs. The new size is polynomial in N. No extra
pair splits, so the same slack estimates hold. The old assignment
extends at zero extra cost, and the old dual extends by copying each
value. Thus W is unchanged. Every optimal Lipschitz potential is
constant on copies at distance zero, and still has the prescribed
difference on each original pair.

Now charge Σₑ ‖bₑ‖ in place of d ε. We may suppose this is at most
L^(3/2) S. For each original row choose one copy of x on the X shore
and one copy of y on the Y shore minimising their respective noise
norms. Discard the row if either minimum exceeds N^(−1/4)/8. Each
discard costs at least N^(7/4)/8 since the copies are disjoint.
Thus the total number discarded is

    O(L^(5/2) N^(8−7/4)) = o(N⁷).

For every eligible H at every scale we had at least N⁷/2 surviving
rows before these discards. The average squared norm in property 3
can therefore increase by at most a factor of two, by nonnegativity.
The chosen copies on every remaining row require exactly the same
mask difference as before, up to the allowed small noise. The scale
argument applies with 6t in place of 3t.

Consequently even testing all **opposite-shore** differences forces

    Σᵢ sᵢ σᵢ + Σₑ ‖bₑ‖ ≥ Ω(log^(3/2) d') S,

where d' is the enlarged shore size. The duplicate profiles also
explain why this is a limitation of the certificate. An assignment
algorithm could cancel the balanced duplicates before starting.
