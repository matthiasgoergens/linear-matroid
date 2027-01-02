# Predict whole bucket addresses from a sparse sample

[Omitting pins](GRID_OMISSIONS.md) extends sparse access to a tower of buckets using the paid prior as advice and O(n) expected comparisons.

The [positive-pin decoder](PREFIX_PINS.md) can charge an address
**once**, however many boundaries it crosses. The two quantities
controlling its error each correspond to an algorithm on the true
bucket minors. Neither the number of buckets nor the sum of the
prefix slacks occurs in the error bound.

As a consequence, on the [paid critical distributions](../prediction/PAID_DENSITY.md)
with game parameter j, this predicts almost every address for
**any** number B of equal-size buckets with log(2B)=o(j³).
Only a vanishing fraction of the labels need participate in
comparisons. This improves the range in the previous pin argument.
It costs o(n log(2B)) expected comparisons, which can still exceed n.

## The two quantities

Use a uniformly dense matroid on n labels, rank ρn, so
r(A) ≥ ρ|A| everywhere. Let P₀=∅ through P_B=E be the cumulative
sets in any ordered partition in actual price order. Let Iᵢ be the
ith bucket and Mᵢ its matroid after contracting Pᵢ₋₁. Write rᵢ for
the local rank. Put

    H = Σᵢ max over Y ⊆ Iᵢ of (ρ|Y| − rᵢ(Y)),
    N = direct sum over i of Mᵢ*.

* Contract a maximising Y in each Mᵢ and take the direct sum
  of the remainders. Its rank exceeds ρ times its size by exactly
  H. All its greedy winners win globally, since the added
  contractions can only inhibit a win in the true slice.
* On N in reversed order let vⱼ be mean nullity and cⱼ the
  expected number of noncoloops of a product sample of rate 1/j.
  Put g=max(0, max over 2≤j≤J of jvⱼ−2cⱼ). This much expected
  winner credit is attainable on the original labels, charging
  twice the size of an exact request and O(Jn) extra comparisons,
  by [discounted filtering](../sampling/CORE_THINNING.md). As
  [before](PREFIX_PINS.md#what-pays-for-a-missed-label),
  vⱼ ≤ g+(2/3)^(j−1)n for 1≤j≤J.

Both implementations require the true partition. The **predictor**
below only needs the addresses of the sampled labels.

## The address bound

Fix 0<t<ρ, β=ρ−t and f(A)=r(A)−β|A|. Give the decoder the
addresses of independent rate-p pins. At each i, let Aᵢ minimise
f subject to containing the pins in Pᵢ. Use the inclusion-minimal
minimiser. These sets are nested by submodularity. Predict the
first bucket i with x in Aᵢ, using the last bucket if none exists.
A₀ is empty since f(X)≥t|X|. For counting late errors we can
charge unassigned labels as late even in the last bucket.

Let e count early labels. Let μn be the expected number late,
including unassigned labels. For k≥1 and J=floor((1−p)^(−k))≥2,

    t e ≤ H,                                                     (1)
    β μ^k ≤ g/n + (2/3)^(J−1) + (k−1)t.                        (2)

The first holds on each draw. Both are pointwise in the order.
For fixed p>0, ρ≥1/2 and target δ>0, first choose k so that
(2/3)^(J−1) < δ^k/16, then t<1/4 with kt<δ^k/16.
If H/n < tδ and g/n < δ^k/16, fewer than 2δn addresses are
wrong in expectation. The price for taking p small can be severe.

## Early labels

Write Bᵢ=Pᵢ ∪ Aᵢ. The early labels actually in Iᵢ are
Eᵢ=Iᵢ ∩ Aᵢ₋₁. Set D=Pᵢ ∪ Aᵢ₋₁. Since Aᵢ ∩ D still
contains the required pins, submodularity and optimality give
f(Bᵢ) ≤ f(D). Apply submodularity again to Pᵢ and Bᵢ₋₁.

    f(Bᵢ)−f(Bᵢ₋₁) ≤ f(Pᵢ)−f(Pᵢ₋₁ ∪ Eᵢ).

Summing cancels both chains' endpoint charges, leaving

    Σᵢ [rᵢ(Eᵢ)−β|Eᵢ|] ≤ 0.

Adding t e gives (1). In particular the actual early sets
themselves witness the deficit. We never paid for the distance
from a prediction to the bucket where the label finally turns up.

## Late labels

Run k independent copies for the proof only, superscript a.
Now let Uᵢ be the union of their Aᵢᵃ and Bᵢ=Pᵢ ∪ Uᵢ. Let
Lᵢ=Iᵢ−Uᵢ. Start with Bᵢ₋₁. Adjoin each Aᵢᵃ in turn, obtaining
C=Pᵢ₋₁ ∪ Uᵢ. At any intermediate set Z, the intersection
Z ∩ Aᵢᵃ contains the previous pins of run a. Hence

    f(Z ∪ Aᵢᵃ)−f(Z) ≤ f(Aᵢᵃ)−f(Z ∩ Aᵢᵃ)
                     ≤ f(Aᵢᵃ)−f(Aᵢ₋₁ᵃ).

Finish the step by adjoining Pᵢ. Submodularity gives

    f(Bᵢ)−f(C) ≤ f(Pᵢ)−f(Pᵢ−Lᵢ)
                = nullity in Mᵢ* of Lᵢ − β|Lᵢ|.

Sum over i. The left chain costs f(E)=tn, while each copy's
increments telescope to at most f(E), since E is feasible at
the final step. For L the union of the disjoint Lᵢ we obtain

    β|L| ≤ nullity in N of L + (k−1)tn.                        (3)

A label in L was never pinned. All such unpinned labels form a
product sample of rate (1−p)^k ≤ 1/J. Thus expected nullity in
(3) is at most v_J. Expected |L| is the sum of kth powers of
the individual late probabilities, at least n μ^k by convexity.
This proves (2). In particular for k=1 there is no tilt penalty.

## Growing grids on the paid critical prior

Assume failure of the general linear bound and fix d≥2 in
[paid density](../prediction/PAID_DENSITY.md#where-the-new-endpoint-comes-from).
Here j denotes the game parameter, unrelated to a sampling
denominator. Its obstruction (3) gives o(n) expected paid score
even for preparations costing **o(j³ n)** comparisons. Likewise
the [auxiliary rank argument](../prediction/CRITICAL_DENSITY.md)
still gives o(n) expected excess for a sound auxiliary problem
after such a preparation. Indeed for every fixed floor b above the
critical density θ, the higher-floor predictor costs O_b(n) more.
The right side after dividing by n still tends to zero. Then let
b decrease to θ. In that argument the call price and error penalty
are the paid ones.

Consider any grid obtainable in o(j³ n) expected comparisons.
The two implementations above give E H=o(n) and E g=o(n) for
every fixed J. Hence by (1) and (2), averaging over the input
law and using convexity, for any fixed p>0 and δ>0 a fixed tilt
achieves at most 2δn expected errors eventually. A diagonal
choice permits p and the error fraction to tend to zero. Pins
must be independent of the grid conditional on the input order.

For a grid given by sorted pivots with unit-cost boundary tests,
reading all pin addresses costs O(p n log(2B)) comparisons in
expectation after pivot preparation. For equal-size buckets there
is also a direct implementation using comparisons only inside a
sparse sample, as follows.

* Necessarily log n=Ω(j³) on the paid sequence. Sorting everyone
  and reporting the optimum in the paid obstruction would otherwise
  give a contradiction, since at least half the labels win.
  Thus B=n^o(1) whenever log(2B)=o(j³).
* Draw a separate uniform sample without replacement of size
  m=ceil(√n). Sort it and use its empirical quantiles as pivots,
  cutting after sample ranks floor(im/B) for 1≤i<B. For any fixed
  input order the expected total difference of the boundary ranks
  from floor(in/B) is O(Bn/√m)=o(n). Indeed the hth sample rank
  has mean h(n+1)/(m+1) and variance
  h(m+1−h)(n+1)(n−m)/((m+1)²(m+2)), by counting the uniform
  compositions of n−m unsampled labels into m+1 gaps. This bounds
  address errors by the sum of crossed boundary lengths.
* The empirical grid **could** be exposed completely in
  O(m log m + n log(2B))=o(j³ n) comparisons, so the preceding
  estimates apply. In the actual decoder only search the fresh
  pins among the sorted pivots. Total expected cost is
  O(m log m + p n log(2B))=o(n log(2B)).

This removes dependence on the unknown rate of convergence of the
individual prefix bounds when choosing B. It does not bound the
growth of j from below as a function of n. Nor does it solve the
problems inside the predicted buckets.

[Lean](../../LinearMatroid/GridPins.lean) checks the two local
submodular inequalities, stacking any list of decoder updates,
telescoping and terminal arithmetic. The sampling and prior
arguments are written proofs. Run `python3 -B tools/check_grid_pins.py`
for the deterministic inequalities on 504 binary grids with all
pairs of pin masks.
