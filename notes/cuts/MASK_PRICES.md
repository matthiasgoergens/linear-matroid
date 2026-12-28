# Random mask prices bound how many cells can disagree

**Update.** [Zeros-first refinement](ZERO_FIRST.md) proves the additive
bound and K ≤ 2s for every matroid. It orders equal-count signatures
with zeros first, reversing the previous bit convention.

**Update.** [Gaussian prices](GAUSSIAN_CUT.md#unequal-masks-and-unequal-slacks)
also bound the sum of absolute count changes using the slack and
connectivity of each mask.

Fix any matroid and any family of masks Aᵢ. Two labels belong to
the same cell when they have identical membership bits. Write

    F(B) = ∑ᵢ [r(Aᵢ) − |B ∩ Aᵢ|]

for a basis B. No field, equal layer or order assumption is needed
for the next result.

**Cell count theorem.** For any two bases B and H,

    # cells C with |B ∩ C| ≠ |H ∩ C| ≤ 6 [F(B) + F(H)].

In particular if every cell is a singleton, taking the half-half
mixture in the proof improves this to

    |B − H| ≤ 2 [F(B) + F(H)].

This is a bound on counts. Two bases can still choose different
labels in every cell with equal counts. Below we turn the count
bound into a partial prediction algorithm, including for binary
and nonrepresentable matroids. The random prices are for analysis
only. The algorithm uses no samples and makes no comparisons between
cells.

## A variance inequality

Let p be any rational mixture of basis indicators, write p(C) for
its sum over C and extend F by replacing counts by the corresponding
sums. Put v(t) = u(1−u) for u the fractional part of t. Then

    ∑_C v(p(C)) ≤ 2 F(p).                                       (1)

For singleton cells this bounds the entire membership variance of
any prior on optimum bases. Real mixtures follow by continuity.

### Moving a single price

Give every cell C an integer offset a_C and draw independent uniform
prices zᵢ in {1,...,M}. Maximise by greedy with score

    a_C + ∑_{i containing C} zᵢ

on each label of C, resolving ties by fixed label order. Denote the
answer by W and its membership marginals by q. All calculations in
this proof involve synthetic scores alone.

Increase a single price zᵢ. Old winners in Aᵢ remain winners since
their predecessor sets shrink. No new outsider can win. The distance
between the two bases is the increase in the number taken from Aᵢ,
at most the old slack of that mask. For an arbitrary change this
distance is at most the sum of the two endpoint slacks.

Walk from one independent price vector to another by replacing one
coordinate at a time. Every intermediate vector still has the same
product law. Triangle inequality and the last bound give

    ∑ₓ qₓ(1−qₓ) = E |W − W'| ≤ 2 F(q).                         (2)

Within a cell the sum of these variances is at least v(q(C)).
Indeed merge two fractional entries toward 0 or 1 while preserving
their sum. The drop in variance for entries x,y is 2xy if x+y ≤ 1
and 2(1−x)(1−y) otherwise. At most one fractional entry remains.

### Choosing offsets to match prescribed counts

Here is a finite calibration argument. For each M choose integer
offsets minimising

    E [maximum basis score − score of p].

The expression is nonnegative since p is a mixture. Its values lie
on a discrete rational grid by the finite price space and fixed
denominator of p, so a minimum is attained even without a bound on
the offsets.

Change one offset by +1 or −1. If its cell has no other cell within
one score unit, the optimum score changes by exactly the signed
number selected there. In general the discrepancy from this linear
estimate is at most |C|, by comparing optimal values before and after.
For each other cell at least one bit differs. Conditional on all other
prices the score difference is a constant plus or minus one uniform
price. The probability of a near tie is thus at most 3/M per other
cell, uniformly in the fixed offsets. With m cells, both one-step
optimality inequalities imply

    |q(C) − p(C)| ≤ 3(m−1)|C|/M.

Let M grow. Both F and the left side of (1) depend continuously on
the cell sums. Equation (2) and the within-cell bound prove (1).
The proof never requires individual marginals to converge inside
a nonsingleton cell.

### From variance to counting cells

Apply (1) to p = (1−t)B + tH and integrate over t from 0 to 1.
A cell whose count changes traverses a nonzero integer number of
periods of v. Its contribution averages exactly 1/6. The right
side averages F(B)+F(H). For singleton cells take t = 1/2 instead.
Each disagreement contributes 1/4 and there are 2|B−H| of them.

## A partial algorithm for arbitrary matroids

Return to [mask layers](MASK_LAYERS.md). The actual minimum basis is
G. Let L be the sum of slacks of the nested count thresholds at G,
and S = F(G) − L the unweighted rank saving. Choose any integer b ≥ 1.
We make predictions on every cell of size at most b and abstain on
the others. The number of **wrong membership bits** is at most

    2L + 12b S.                                                  (3)

The algorithm uses at most n ceil(log₂ b) comparisons. The bound is
independent of the number of masks and the sizes of the large cells.

Process higher counts first and contract all higher layers in the
problem on each layer. This part uses only ranks. As in
[random refinement](MASK_REFINE.md), the optimum under this change
differs from G in at most 2L bits. In a layer where every label
belongs to j masks, the local total slack s = ∑ r(Aᵢ) − jr(E) is
the same for every basis. The sum of these local budgets is at most S.

Within this layer choose a [locally maximal connectivity cut](LOCAL_CUT.md)
R,T by whole cells. For each small cell C on side T use as its
prediction the greedy answer on C after contracting R and deleting
T−C. Reverse the sides for cells on R. This only needs sorting each
small cell once. Neither the cut nor the contractions depend on the
unknown weights.

For analysis, move R before T stably, and then separately consider
the opposite order. Call the two bases B,H. By the cell count theorem
they disagree in counts on at most 12s cells. We claim that every
other small cell is predicted exactly in this layer.

Indeed, on C in T both the layer answer and the prediction contain
the late winners B ∩ C. For the layer answer we release the contraction
of R, and for the prediction we remove the other T competitors.
The layer answer lies inside the early winners H ∩ C. By local
maximality the prediction has size

    r(R ∪ C) − r(R) ≤ r(T) − r(T − C) ≤ |H ∩ C|.

The last inequality holds because H fills T to rank. Equal endpoint
counts therefore force both sets to be B ∩ C. The reversed argument
holds on R. Even charging b errors on each exceptional small cell
gives (3) after summing and undoing the layers. This proof uses the
two stable orders only as witnesses, so the algorithm need never
solve the large cells.

For example, in an equal-count layer of singleton cells *any* basis
already has at most 4s misses. For cells of size at most b throughout,
(3) gives a constant depending on b for a possibly dependent
prediction. For unbounded cells this leaves a genuine gap to the
[sharp factor two for real representations](MASK_REFINE.md).

## Large cells and small cuts

There is a sharper rank-only error budget. In one layer with ground
E and local budget s, choose any collection of cells to predict.
Write

    w(C) = r(C) + r(E − C) − r(E).

The number of wrong bits in this layer is at most **the sum of the
12s largest widths w among the chosen cells**, using all if fewer.
Add 2L once across layers as before. For a cell of a million labels
and width two this charges at most two bits, even if its count changes.

To see this, fix the actual internal order on C. Both prediction
and layer truth contain the winners when C goes last and are
contained in the winners when C goes first, by predecessor inclusion.
The two extremes differ in exactly w(C) labels. Only the exceptional
cells can contribute. Equivalently, for every integer t ≥ 0 we can
charge

    12s t + ∑_{chosen C} max(0, w(C) − t).

Minimising gives the stated sum by choosing the 12s-th largest width
when available and 12s positive, zero if too few, and the maximum
width (or zero) if s is zero. Using large cells still requires solving
their local minors. A small width alone does not pay for that work.

**Cut consequence.** For any union R of cells, twice its connectivity
is at most the sum of the 12s largest widths over all cells. Indeed
the two stable orders used above change counts monotonically on each
side. On R the count drops from r(R) to r(E) − r(E − R), and the
opposite side gains the same amount. Each absolute change costs at
most its cell width. This argument needs no local maximality.

Moreover **some maximum cut has a side of at most 12s cells**.
Choose a maximiser R with the fewest cells and put T = E − R.
For every cell C in R, moving C across strictly decreases connectivity,
so

    r(R) − r(R − C) > r(T ∪ C) − r(T).

The left side lower bounds its early count and the right side upper
bounds its late count. Thus every cell on R changes count. Apply the
cell count theorem. This gives a search over subsets of at most 12s
cells for the exact cut value, entirely independent of weights.

## Sufficient condition for the general conjecture

On every n-element matroid, prepare masks in expected O(n) comparisons.
Suppose for fixed positive integers b,d that the expected number of
labels in cells of size at most b is at least n/d and

    E [2L + 12b S] ≤ n/(384d).

Then arbitrary matroids admit exact Las Vegas optimisation in expected
O(n) comparisons. Use the more numerous predicted polarity, passing to
the reversed dual for predicted losses. Keep a maximal independent
subset I of those guesses in the chosen polarity. With e incorrect
bits and w chosen guesses at least w−e are retained, since the correct
ones are independent. Thus

    E [|I| − 95 mistakes in I] ≥ E [w − 96e] ≥ n/(4d).

Apply the [noisy reduction](../certificates/NOISY.md#accumulating-guesses) directly
on every minor. No solution of the general mask preparation problem
is claimed. The sufficient condition only needs a positive fraction
in small cells, allowing the other cells to be arbitrarily large.

## Checks

[MaskPrices.lean](../../LinearMatroid/MaskPrices.lean) proves persistence
under promotion, the exact count transfer, the finite product walk
bound under coordinate flip invariance, the offset and variance
arithmetic, and the cell, width, and prediction budget calculations.
The minimisation, limiting argument, probability interpretation and
composition of the algorithms are written proofs.
[The Python test](../../scripts/check_mask_prices.py) enumerates ternary price
grids on 500 binary and Vámos instances. It checks the actual
marginals, several target mixtures, the exceptional-cell counts
and the local predictions. It does not approximate the limiting
offsets.
