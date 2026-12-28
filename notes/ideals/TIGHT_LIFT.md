# One worst order and two disjoint repair problems

Suppose we have solved a cheaper relaxation. How many of its winners
could be wrong? For [interchangeable groups](GROUP_PRICES.md) the
answer takes **no further weight comparisons**. We also get two
independent low-rank problems on disjoint sets, after which at most
twice that many labels remain undecided.

Let M have rank function r on E. Choose any family F containing ∅
and E and closed under intersection and union. Use the relaxation N

    |I ∩ U| ≤ r(U)    for U in F.

This is the [ideal extension](IDEAL_GAP.md), with rank on P equal to
the minimum of r(U) + |P − U| over F. Indeed F consists of the ideals
of the relation in which x precedes y if every member containing y
contains x. Each ideal is the union of the smallest members containing
its elements. Group unions are one example.

Write Y for the minimum basis in N. All orders below are strict,
cheapest first. We retain only Y from the computation. An order is
compatible if its N answer is Y. Write G for its M answer.

## Construct a worst order without seeing the prices

Keep the tight sets U in F, those with |Y ∩ U| = r(U). Take **any**
maximal chain of these sets, from A₀ = ∅ to Aₖ = E. Visit each layer
Aᵢ − Aᵢ₋₁ in turn, first its Y labels, then its remaining labels.
Break ties arbitrarily. Run M greedy on this artificial order to get B.

**Theorem.** This order is compatible and attains

    max compatible |G − Y|
      = |B − Y|
      = ∑ᵢ [r(Aᵢ) − r(Aᵢ₋₁ ∪ (Y ∩ Aᵢ))]
      = min |X − Y| over M bases X saturating every tight set.

In particular the value is independent of the chosen chain. It counts
missing winners. Double it to count wrong membership bits.

For example, take two parallel pairs {a,b}, {c,d}, and use a single
group. If Y = {a,b}, one outsider must win. The construction may pick
B = {a,c}. Deleting b guarantees a. Contracting c rules out d. Which
of a,b and which of c,d actually wins still depends on the prices.

## Proof

The tight sets are closed under union and intersection by submodularity
and feasibility. None can split a layer. Otherwise intersect it with
Aᵢ and adjoin Aᵢ₋₁ to insert another tight set in the chain.
Greedy in N accepts each layer's Y labels and rejects its outsiders
since Aᵢ is tight. Greedy in M has r(Aᵢ) winners through that layer.
Hence B and Y have identical layer counts, so B saturates every
tight set too. Rank increments on the outsider portions give the sum.

Take **any** M basis X saturating those sets. Temporarily delete
D = Y − X. In every compatible order all W = Y ∩ X win after deletion.
To see this, fix x in W and take the strict prefix P before x.
Choose U attaining the N rank formula on P. Since

    r_N(P) = |P ∩ Y| ≤ |Y ∩ U| + |P − U| ≤ r(U) + |P − U|,

both inequalities are equalities. U is tight, excludes x, and
contains every earlier outsider. All earlier surviving labels
therefore lie in U ∪ (X − x). This set has rank at most r(E) − 1
since X fills U and x is outside U. Adding x restores full rank.
Thus x wins even against all earlier surviving labels together.

Every true outsider winner survives the deletion too, by diminishing
returns. Consequently at most r(E) − |W| = |X − Y| outsiders win.
Taking X = B proves all equalities.

## Two calls in parallel

Set d = |B − Y|. These calls use the true order and its reverse.

1. On E − Y solve M after deleting Y − B and contracting Y ∩ B.
   This has rank d since B survives deletion. Its d winners contain
   **all** true outsider winners, by the proof above.
2. On Y solve the dual after deleting B − Y and contracting
   E − (Y ∪ B). Its d winners contain **all** true losers in Y.

For the second call use the complementary family {E − U}. Its
dual-rank quotas on a basis complement are precisely the original
quotas by r*(E − U) = |E − U| − r(E) + r(U). Tightness corresponds,
and B's complement fills every dual tight set. Apply the same proof.

Now contract all certified winners and delete all certified losers.
The remaining problem has 2d labels and rank d. No guesses about the
identity of an error were used. For d = 0 return Y immediately.

This gives an observable stopping test for a proposed grouping.
For example with P as in [single-use repair](../general/KEY_SEAL.md), d ≤ n/P
suffices for expected linear additional comparisons by direct repair.
The two disjoint calls give a different option if the resulting
minors are easy. Finding cheap relaxations with small d on arbitrary
inputs remains open. Even for a single group d can equal half the
ground set size up to one label (one parallel class and many coloops).

[Lean](../../LinearMatroid/TightLift.lean) checks survival and the outsider
bound from the per-winner saturated cuts. The lattice construction
and dual reduction above are written proofs. The [finite check](../../scripts/check_tight_lift.py)
enumerates all 68 labelled four-element matroids, all 355 such families
and every strict order.
