# A quadratic cost for guessing where to compare

[Routing these pairs](../lower-bounds/NETWORK_SHIFT.md) requires order n log n public wires even at unrestricted depth, and quadratic backward records after a small number of stops.

[Lifting an arbitrary child](../lower-bounds/TRANSLATION_LIFT.md) extends the translation construction to any number of rounds.

[Half elimination](../projections/HALF_ELIMINATION.md) recovers hidden
adjacent pivotal pairs from their union and one exterior solve.

[Random pairing versus fixed batches](../rivals/CLONE_BATCH.md) gives sharp
one-round prediction bounds for p groups of interchangeable labels.
Random comparisons cost Θ(n + p²) in the worst case and a fixed
comparison graph costs Θ(np).

[The last nonlocal rival](../rivals/RIVAL_BLOCKS.md) gives expected
O(n log(2 + log* n)) comparisons at bounded fractional tree load
and width, allowing unboundedly many groups per target.
[Hidden translations](../rivals/RIVAL_SHIFTS.md) force large load for fixed trees.

[Switch networks](BUTTERFLY.md) force exponential comparison graphs
at every growing accuracy scale up to order log n, even after a
small linear comparison budget. This holds for sparse job assignments
and simple subcubic spanning trees.

On a binary matroid supplied as two disjoint bases, a single batch
needs **Ω(n²) expected comparisons** even to [predict](../repair/PREDICT.md)
a rank-sized set missing at most n/96 winners in expectation. This
is sharp by comparing every pair. On the hard distribution two batches
recover the exact answer with O(log n) followed by n/6 comparisons.

There is a quantitative obstruction to starting with a short adaptive
phase. For a ≥ 0, on a family of sizes n, even **a arbitrary bits about
the input** followed by one batch require Ω(n²/(a+1)) expected
comparisons for the same prediction guarantee. In particular a linear
final batch needs linear information in the worst case. The matroid
can depend on the budget. The [earlier round bound](../lower-bounds/BATCH_BARRIER.md)
handles more rounds with a weaker dependence on n.

## A hidden translation

Imagine two lists of targets. The answer takes one label from each
matched pair, whichever comes first. Each pair is consecutive in the
weight order. So flipping a pair changes two memberships, yet changes
only one possible comparison. We want many possible matchings with
disjoint edge sets, all in **one known matroid**. A cheap set of
additional elements will select the matching by contraction.

Use r = 3^k, k ≥ 1, and index coordinates by the additive group
V = (Z/3)^k. Work in two copies of F₄^r viewed as a binary vector
space of dimension 4r. Write t² = t+1, so t³ = 1. The 4r targets are
the coordinate vectors times 1 and t, on the left and right. Write
them as L(i,c), R(i,c) for i in V and c in {1,t}.

For each s in V let u_s(i) = t^(s·i). These vectors form a field
basis. Pairing u_s with u_{−h} by the ordinary dot product gives 1
for s = h since r is odd, and zero otherwise by summing over a
coordinate with a nonzero exponent and using 1+t+t² = 0.

Include the 6r selector columns

    c (u_s, t^j u_s)      for j in {0,1,2}, c in {1,t}.

For each selector with j = 2 add a separate private binary coordinate
to that column and introduce its unit vector as a new label, the mate.
There are now n = 12r labels and two disjoint bases of size 6r.

* The targets and mates are the coordinate basis.
* Among the selectors, the private coordinates force all j = 2
  coefficients in a dependence to vanish. For each s the two slopes
  1 and t give independent field vectors, each supplied with both
  binary multipliers.

Choose d uniformly in V. Order the labels from cheapest to dearest.

1. Put the mates first, then all selectors with j = −s·d.
2. Put the target pairs L(i,c), R(i+d,c) in fixed index order,
   with independent fair orientations inside the pairs.
3. Put all remaining selectors last.

Use fixed label order within the selector groups. Modulo the mates,
the early selectors span the graph of the translation T sending
e_i to e_{i+d}, since (T u_s)(i) = u_s(i−d) = t^(−s·d) u_s(i).
The map (x,y) ↦ Tx+y has exactly this graph as kernel in characteristic
two. Thus the 4r early labels are independent, and the target images
are a binary basis repeated twice with the designated pairing.
Greedy takes all early labels, the first of each pair and nothing else.

## The cost of one batch

Fix the private coins. Each comparison can inspect the orientation
of at most one address (d,i,c) across **all** shifts. Only a direct
comparison of L(i,c) with R(h,c) can do so, for d = h−i. Give the
decoder the shift for free after probes are chosen. At every unprobed
address flipping the fair bit leaves the transcript unchanged, so
the expected symmetric difference on its two labels is one, even
for a decoder predicting both or neither.

With Q comparisons and K missed winners, averaging over shifts and
coins gives

    2 E K ≥ 2r − E Q / r.

Indeed, the symmetric difference is 2K for rank-sized predictions.
Thus E K ≤ n/96 forces E Q ≥ 7r²/4. The inequality is tight for
0 ≤ Q ≤ 2r² with the shift given afterwards. Probe distinct addresses
and guess one endpoint of every unseen pair.

For the two-batch upper bound on this support, compare a fixed target
with the j = 0,1 selectors of multiplier 1 for each standard unit
frequency s. The early slope, possibly 2 by elimination, reveals
one coordinate of d. Then compare just the 2r actual pairs. This
algorithm assumes the promise on the order.

## Advice, even about the orientations

Take b = 32(a+1) independent copies in direct sum, concatenating
their orders, so n = 12br. Fix all independent coins. There are
at most 2^a plans, each specifying probes and a decoder. We can give
all the shifts to each decoder after probing. We bound the chance
that **any** short plan works, since conditioning on the actual
advice could bias the unqueried bits.

Fix a plan of length at most br²/64. Let X_j be the fraction of the
2r actual pairs probed in copy j. These variables in [0,1] are
independent over shifts, and ∑ E X_j ≤ b/128 by address counting.
By convexity, E exp(X_j) ≤ 1+(e−1) E X_j. Hence

    Pr[∑ X_j ≥ b/2] ≤ exp(−b/2 + (e−1)b/128) ≤ exp(−b/4).

Otherwise at least br actual pairs are unseen. Conditional on the
shifts and the probed orientations, the fixed decoder's losses on
those m ≥ br pairs are independent in [0,2], each of mean one.
Hoeffding gives probability at most exp(−m/8) of total loss ≤ m/2.
In particular a rank-sized prediction with K ≤ br/4 requires loss
≤ br/2. The union bound over all plans gives probability at most

    2^a (exp(−b/4) + exp(−br/8)) < 1/4

that a short plan attains this accuracy. The same holds after
restoring the coins. But E K ≤ n/96 = br/8 requires probability at
least 1/2 of that accuracy, so with probability at least 1/4 the
chosen plan exceeds the length cutoff. This proves the claimed
expected bound. An adaptive prefix of at most a comparisons fits
the model by using its answer bits as advice.

## Scope and checks

The [Lean counting theorem](../../LinearMatroid/ShiftPairs.lean) proves
the single-batch loss inequality in unnormalised form given distinct
addresses, flip permutations and comparison locality. Use a tape
of 2r orientations, reused across the r alternative shifts, and
dummy addresses for irrelevant probes. The binary representation,
its locality proof and the advice extension are mathematical arguments
above. [The binary rank test](../../scripts/check_shift_pairs.py) checks both bases
and every translation for k = 1,2,3.

This rules out one way of obtaining an approximate answer. The
selectors themselves are easy to learn on this distribution, so
the example leaves the [partial prediction route](../certificates/NOISY.md) open.

[Information before choosing tests](SHIFT_ADVICE.md) extends the
advice method to rules across copies and to families of ordered
reports sharing all their comparisons.
