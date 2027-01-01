# Additive refinement for every matroid

[Transferring forecasts across cuts](../layouts/MASK_SCALE_TRANSFER.md) extends the layout area bound to trees and gives linear comparisons under a uniform budget over bases.

**Update.** [Hidden subsequences](../lower-bounds/HIDDEN_CHAIN.md) allow advice to
order just the winners, or just the errors of a reference prediction.

Suppose we have k guesses about the greedy minimum basis G. Each guess
is a set Aᵢ of labels that we hope G fills to rank. The guesses may
overlap arbitrarily. Count a repeated guess with its multiplicity.

**Theorem.** There is a deterministic basis H computable with weight
comparisons only between labels with identical membership signatures,
such that

    |G − H| ≤ F = ∑ᵢ (r(Aᵢ) − |G ∩ Aᵢ|).

This holds for **every matroid**. Two parallel labels with opposite
one-bit memberships in two masks attain equality if the cheaper one
comes second in the prescribed order.

## Algorithm

Give each label its vector of k membership bits. Order the cells by

1. **More ones first.**
2. **Zeros first** at the first differing bit, in any fixed bit priority.

For example the two-one signatures on four bits occur in order
0011, 0101, 0110, 1001, 1010, 1100.

For each cell solve the restriction to it after contracting the union
of all earlier cells. Take the union of these answers. Equivalently
this is greedy in the prescribed cell order, keeping the true order
within cells. The algorithm never has to learn how the cells interleave.
A fixed label order can resolve weight ties throughout.

## Why zeros go first

In a layer where each label belongs to j masks, set

    s = ∑ᵢ r(Aᵢ) − j r(E).

This is nonnegative, since it equals the total slack at every basis.
Use ranks local to the current minor. Take the first bit A and put
Z = E − A. Promote Z stably. Old winners in Z still win, since
predecessors only disappear. Old losers in A still lose. The number
of changed winners is at most

    λ = r(Z) + r(A) − r(E),

since the new basis takes r(Z) from Z and the old one took at least
r(E) − r(A).

Continue in the restriction to Z and the contraction by Z on A.
For each other mask B the two new ranks sum to

    r(B ∩ Z) + r(B ∪ Z) − r(Z) ≤ r(B)

by submodularity. Crucially the remaining membership counts are
j on the first side and j−1 on the second. So for j positive

    s_Z + s_A ≤ ∑_{B remaining} r(B) − j r(Z) − (j−1)(r(E)−r(Z))
              = s − λ.

The full cost of the split has disappeared from the children's
budget. For j zero there is only one signature. Induction and the
triangle inequality prove the bound s. In fact the **sum of all
split connectivities** is at most s. Putting A first instead gives
only s on the right, which explains why the previous recursion lost
a harmonic factor. [Interpolation](MASK_INTERPOLATION.md) still gives
a distinct result over fields for that other bit priority.

## Unequal counts

First stably group the labels by decreasing number of ones. For Dⱼ
the set of labels with at least j ones this costs at most

    L = ∑_{j=1}^k [r(Dⱼ) − |G ∩ Dⱼ|]

by promoting D₁, then D₂, and so on. A promotion costs exactly the
current slack, and earlier promotions preserve every old winner in
the next set. Inside layer j contract D_{j+1} and restrict to the
labels with exactly j ones. These minors are fixed by the masks.

For any bit, its ranks in these successive slices sum to at most its
original rank by diminishing returns. The terms j times layer rank
sum to ∑_{j=1}^k r(Dⱼ) by telescoping. Thus all local budgets together
are at most S = F − L, proving the theorem.

## Exchange batches without determinants

There is a stronger certificate in a single equal-count layer.
Contract common winners and delete common losers of the two scans.
Both answers survive with the common part removed, since they meet
the fixings. Call the disjoint residual bases X (true) and Y (predicted),
of size d. We can partition both into corresponding batches Xᵢ, Yᵢ with

    Xᵢ ⊆ Aᵢ,    Yᵢ ⊆ E − Aᵢ,    Y − Yᵢ + Xᵢ a basis for each i.

The guarantee is for each exchange starting from Y. Restore the common
winners to get the same guarantee in the layer. The case k = 0 is
trivial since then the scans agree.

Here is the matroid union argument. For bit i take a copy of the
residual matroid, force Y ∩ Aᵢ as coloops by contracting and adding
them back freely, and make X − Aᵢ loops. Each copy has rank d.
Ask for k bases, one per copy, using each x once and each y exactly
k−1 times. This is precisely the desired assignment. By matroid union
it suffices that on each U ⊆ X, V ⊆ Y the sum of copy ranks on U ∪ V
is at least |U| + (k−1)|V|. Indeed replace labels by the requested
number of parallel clones in each copy. The hardest inequality for
a fixed support uses every clone, and total demand is kd.

Form N by contracting V and deleting X − U. The rank is d−|V|.
The sum of copy ranks in the inequality is

    k |V| + ∑ᵢ [r_N(Aᵢ) − |(Y−V) ∩ Aᵢ|]
      = k |V| + s_N,

where masks in N are restricted to its ground set. This follows by
counting the independent set V first in each copy, then contracting
the forced members outside V. The predicted scan in N still chooses
Y−V, since the order restricts and the fixings agree with Y.
Deleting X−U preserves all U winners in the true scan. Contracting
V can remove at most |V| of them, by first promoting V. Thus the
two answers in N differ by at least |U|−|V| winners. The theorem
on N gives s_N ≥ |U|−|V|, exactly the required inequality.

## Consequences

* Two orders agreeing within cells in one layer give answers at
  distance at most 2s via their common prediction. In particular
  [maximum cell connectivity](LOCAL_CUT.md) satisfies **K ≤ 2s**
  by promoting opposite sides of the cut. The
  [boundary examples](MASK_REFINE.md#the-constant-two-is-sharp-for-arbitrary-cell-orders)
  approach equality. The general bound for any within-layer
  interleaving becomes L + 2S.
* By [cut decay](CUT_DECAY.md), removing at most 4s whole cells by
  mixed deletion and contraction suffices to leave a direct sum
  across the remaining cells. Each round removes at most the current
  K cells and at least halves K.
* For the general comparison problem, it suffices on **every minor**
  to prepare guesses and solve the cells in expected O(n) comparisons
  with expected F at most n/24. The prediction has the correct size,
  so [fresh square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
  applies. Bounded cell sizes suffice for the local solves. Finding
  such guesses in general remains open. Taking no masks illustrates
  the obstacle perfectly. It gives zero slack and leaves the whole
  optimisation as one cell.

## Verification

[ZeroFirst.lean](../../LinearMatroid/ZeroFirst.lean) proves `additive` from
the unit-increment and diminishing-returns rank interface and a list
covering the ground set. Lists run expensive first. `stage` contracts
higher levels, `losses` recursively splits zeros first, and `miss`
counts true greedy winners rejected by the resulting local scan on
their cell. The proof compares those scans directly with the original
greedy tests, avoiding a need to construct intermediate permutations.
The final inequality adds the number of true winner incidences to
misses on the left, with the sum of mask ranks on the right.

The exchange-batch argument and algorithmic corollaries above are
written proofs. [The checker](../../scripts/check_zero_first.py) compares local
solves with a stable scan and searches for the batches on small
binary and Vámos instances.
