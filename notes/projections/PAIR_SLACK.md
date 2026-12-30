# Requiring feasibility in both directions can destroy the gain

[Adaptive pairing](DIRECTED_ROUNDING.md#beyond-reversible-designs) realises the directed solution using only pairs that permit movement both ways at the moment of comparison.

Here is a limitation on the [paired movement and weighted Hall tests](FACE_FLOW.md).
Start at the uniform half basis. Even if we knew the entire price
order, we could fail by insisting that reversing every proposed move
simultaneously must also be feasible. In particular no randomisation
of orientation-independent feasible pair designs rescues these scores.

This example satisfies even the structural promises of the
[power test](../prediction/POWER_SURPLUS.md) for sufficiently large
parameters. It concerns the scores F and H. The original optimisation
problem on this example is easy.

## A staircase with one spare place

Fix g ≥ 2, even L ≥ 2 and t ≥ 2. There are m = Lt levels of 2g
labels each, n = 2gm. A basis has gm labels, with at most gi+1 in
the first i levels for 1 ≤ i < m. This nested matroid is its own
dual up to reversing the levels, by complementing the inequalities.
The vector v with all coordinates ½ is feasible.

The rank of X is the minimum of |X|, gm and gi+1 plus the number
of members beyond level i over all proper positive prefixes. Indeed
scanning the levels, keep the smaller of the new quota and the
previous count plus new arrivals. Consequently the fractional basis
constraints are precisely the prefix bounds, total mass and box
constraints. Each rank term strictly exceeds |X|/2 for nonempty
proper X. Girth and cogirth exceed g.

Partition the levels into t consecutive runs of L. All labels of a
run precede those of the next in cheap-first order. Within a run
**later levels are cheaper**, with arbitrary internal orders. For
every true cheap prefix X,

    0 ≤ r(X) − |X|/2 ≤ 1 + gL.

Indeed the complete preceding runs contribute at most half their
size plus one to rank. Take g above the fixed cutoffs and let both
L and t grow. Then ρ = θ = ½ and this discrepancy is o(n).

## One order defeats every symmetric proposal

Take any fractional basis c for which 1−c is also feasible.
This includes the result of any disjoint paired moves from v that
allow either orientation, even with pair-specific amounts. Applying
the prefix cap to both vectors gives

    |c(first i levels) − gi| ≤ 1.

I claim that for every such c simultaneously,

    F(v,c) ≤ H(c) ≤ t(g+2) = o(n).

Use the [weighted Hall formula](FACE_FLOW.md#a-stronger-weighted-hall-test).
Fix any donor set Z. In each run with positive donor capacity in Z,
locate its first such level in structural order. It contributes at
most g since each label has donor capacity at most ½. Earlier levels
contribute nothing.

In every strictly later level of this run, **all positive-capacity
recipients are successors**. The price is cheaper, the donor has
positive mass, the recipient has room and shifting right cannot
increase any prefix. On the suffix of the run after that first level,
the total donor capacity minus total recipient capacity equals the
mass minus half the size. This is at most two by subtracting the
prefix estimates at the two ends. Charge these recipients once per
run, ignoring any others. This proves the claim.

The opposite orientation need only be feasible for the entire
proposal. Even an adaptive choice among exponentially many such
proposals cannot change the bound.

## Using the actual direction

On exactly the same inputs we can attain F = H = n/4 by directed
pair moves of size ½. In each run take all labels in its later half
of levels. In the first run add the cheapest label from its earlier
half. In the last run remove the dearest label of its later half.
This is greedy. After each nonfinal run the prefix quota is full.
Within a run the stated winners fit, and prices visit the later half
first. The first run has one extra place and the last one fewer.

Pair winners to losers in the same run as far as possible, then pair
the extra two first-run winners to the two spare last-run losers.
Each winner is cheaper than its partner. Shift half a unit to each
winner, obtaining the exact basis. No improving arrows remain.
Reversing all the moves would overfill a prefix halfway through the
first run when gL/2 > 2.

This construction uses only linear comparisons given the run layout.
Even without a promise on prices, one can test the ordering of the
levels by comparing consecutive level extrema in the proposed price
order and abstain if it fails. What remains open is how to choose
directed moves for general matroids. The example also leaves room
for changing the starting fractional basis or using more of the
final face than the Hall score measures.

[Lean](../../LinearMatroid/PairSlack.lean) checks the reflected prefix
estimate, monotonicity of prefix loads and the per-run arithmetic.
The matroid and order constructions above are written proofs.
