# Halving the number of distant pairs

[Sorted sample conflicts](CHAIN_CONFLICTS.md) give deterministic constant-fraction
prediction for log L = O(n/log n) with adaptive probes after sorting.

[Long pauses](../lower-bounds/HALVING_STALL.md) can occur because the entire family
of bases is close to one prediction. What if we count only distant
pairs? Here is a sufficient condition and a limitation on how we
could prove it.

## A sufficient condition

At a comparison history take all unrefuted bases. Count ordered pairs
(B,D) at distance |B △ D| > n/48, with count F. If F is zero,
predict any surviving basis. Its error in the metric |G ∖ B| is at
most n/96. If F is positive, choose a comparison for which **each**
outcome kills a constant fraction of those pairs, killing a pair
whenever at least one endpoint is refuted. Since F ≤ 4^n initially,
O(n) comparisons suffice for prediction if such questions always
exist. The [prediction reduction](../repair/PREDICT.md) then gives expected
linear comparisons if the rule is available on all required minors.

For example this works on uniform matroids, at every history.
Draw a uniform distant pair and then a fair endpoint. Write p_i for
the resulting membership probabilities. The probability of a
disagreement at i is at most 2 min(p_i,1−p_i), so
V = Σ p_i(1−p_i) > n/192. For two independent draws X,Y from
the endpoint distribution, let a_ij be the probability that i is
in X and j is outside. Then

    Σ_ij a_ij a_ji = E |X ∖ Y|² ≥ (E |X ∖ Y|)² = V².

Hence for some i,j both probabilities exceed 1/192². Each comparison
outcome refutes at least that much endpoint mass since every swap
is available. The fraction of pairs killed is at least the fraction
of endpoints killed. Positive mass in both directions also shows
the comparison has not been determined.

## Limitation even on widely separated menus

One tempting strengthening would ask the same question for *every*
menu of possible answers. On a binary matroid there are menus for
which **every consistent transcript of q questions** leaves a
fraction

    1 − O(q² (3/4)^m)

of the distant pairs genuinely possible, with n = 2^m. This holds
even if a candidate is discarded whenever no total order realising
it extends the history. The transcript can be adaptive. In
particular a constant fractional reduction can require
Ω(n^(log₂(4/3)/2)) comparisons from the empty history.

Take the [binary evaluation matroid](AFFINE_ORDER.md) for odd m
and d = (m−1)/2, and the menu of all distinct images of the
weight-at-most-d Boolean ball by invertible affine maps. Each is a
basis. The menu restricts answers only. The order realising an answer
can be arbitrary. Uniform affine maps give the uniform distribution
on this menu by the equal sizes of the fibres in a group orbit.

Consider the standard ball basis. An exchange removing x and adding
y requires support(x) ⊆ support(y). Indeed if the replacement is a
basis there is a linear functional one on y and zero on every other
column in the replacement. This is a polynomial of degree at most d.
On the subcube of subsets of y it is determined by its values on
subsets of size at most d. To see this, its constant coefficient is
its value at the empty set, and induction on subset size determines
each coefficient by subtracting all proper-subset terms. Without
x on this subcube all these values would be zero, a contradiction.

Thus there are at most 3^m directed exchanges, one of 00, 01, 11
in each coordinate. The affine group is transitive on ordered pairs
of distinct labels (extend each nonzero difference to a basis and
translate). For a uniform menu basis the probability of a given
directed exchange is at most 3^m/(n(n−1)).

Fix any transcript and its at most 2q touched labels. If a basis has
no exchange with both endpoints touched, it is realisable. Place
untouched winners first, all touched labels in a consistent order,
then untouched losers. Every exchange goes from an earlier winner
to a later loser, which certifies the basis by the fundamental
circuit test. A union bound over ordered touched pairs proves the
claimed loss estimate for menu bases. No independence between
queries is needed.

Finally the menu is closed under complementation by translation
with the all-ones vector in ball coordinates. Two independent
uniform menu bases have expected symmetric difference n/2. At least
a third of ordered pairs therefore have distance at least n/4.
Conditioning on distance greater than n/48 and counting a loss
at either endpoint costs only a constant factor. The same proof
works if we count just complementary pairs.

This defeats the arbitrary-menu strengthening. It does not show
that the menu arises as the full unrefuted family of a comparison
history, or that a solver has to spend superlinear comparisons.
It also illustrates why the promised affine *orders* in the earlier
note are substantially more informative than the promise on bases.

[AffineExchange](../../LinearMatroid/AffineExchange.lean) proves vanishing
on a subcube by induction on coordinates, the support restriction
given the separating polynomial, and the 3^m bound for distinct
pairs. The group orbit and transcript arguments above are on paper.

[Short conflicts](SHORT_CONFLICTS.md) now resolve the affine menu
in expected linear comparisons even on arbitrary realising orders.
[Six-label cycles](UNIVERSAL_CONFLICTS.md) work for every matroid
with a sufficiently small menu.
