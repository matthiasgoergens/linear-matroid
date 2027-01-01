# One quota makes every grouped rank indecomposable

[Counting jumps on hidden chains](CHAIN_PROJECTION.md) permits arbitrarily many prices per auxiliary chain.

[Parity drift](../lower-bounds/PARITY_DRIFT.md) rules out fixing a
single rounded rank by submodular corrections. Splitting the rank and
rounding its summands separately succeeds on that example. Could the
difficult instances always have a useful additive split?

**Every grouped rank is the restriction of an extreme ray.** The
extension uses two banks of free elements and one truncation. It
preserves the comparison problem up to linear work in the number of
keys. It also preserves the possibility of accurate halving up to
constant factors and a small additive error. In particular, exact
additive decomposition can disappear while approximate halving
remains easy.

Here extreme means in the cone of normalised monotone submodular
functions over the reals. The construction is also extreme modulo
modular functions in the full submodular cone.

## Construction

Let F be the rank of a matroid grouped into m keys on v labels.
Write R = F(full) > 0 and choose an integer 1 ≤ W ≤ R. A bank
of mass s consists of new keys of positive integer weights at most W
whose subset sums include every integer from 0 to s. These weights
are public multiplicities, independent of the unknown key order.

Start from total zero. At current total t append weight
min(t+1,W,s−t) until done. The old interval and its translate
touch or overlap. Doubling t+1 until the cap or final step gives
O(log(1+W) + s/W) keys for positive s. Use disjoint banks

* A of mass R, built from a bank of mass R−1 and one separate unit e,
* B of mass R.

Write w for their additive weight. With S old and T new define

    Q(S,T) = min(R, F(S) + w(T)).

Take the direct sum with 2R free labels and truncate to rank R.
This uses v' = v+2R ≤ 3v labels and m' = m + O(log(1+W)+R/W)
keys. With W = min(R,⌈v/m⌉), every new key has at most the rounded
average old multiplicity and m' = O(m + log(1+v/m)).

## Rigidity from tight sets

Suppose Q = G + H with both summands normalised, monotone and
submodular. Any attained upper bound by the full value or by the
sum on disjoint pieces is attained by both summands, since their
nonnegative slacks sum to zero. In particular any collection of
bank keys of weight R has G value C = G(full), equal to the sum
of its G singleton values.

Choose representatives A(t), B(t) of every weight 0 ≤ t ≤ R.
In A avoid e whenever t < R. Write a(t), b(t) for the G values
of these sets and u = G({e}). For 0 ≤ t < R compare two ways to
fill the same space next to B(R−t−1). Tightness gives

    a(t+1) + b(R−t−1) = C = a(t) + u + b(R−t−1).

Thus a(t) = tu, C = Ru and b(t) = tu. Any individual bank key of
weight t can be completed by the opposite bank, so it too has
G value tu. Any old set S can be completed by B(R−F(S)), giving
G(S) = uF(S). For an arbitrary mixed set with F(S)+w(T) ≤ R,
the sum bound using S and the individual keys is tight. Above R
the full-value bound is tight. Hence G = uQ everywhere. This
proves extremality. Since e has value one, an integer split forces
one summand to vanish.

Every last marginal of Q is zero since one whole bank remains
even after deleting any single key. For a signed decomposition
subtract each summand's constant and its modular function of last
marginals. Diminishing returns makes both remainders monotone, and
they still sum to Q. This proves the assertion modulo modular terms.

## Comparison equivalence

On any old order append all bank keys in a fixed order. Their
comparisons are then free and the old greedy counts are unchanged.
Conversely solve the old problem in the induced order. Place the
winning counts and the bank weights on their respective keys and
keep just the first R units. This gives the exact greedy counts of
Q, since truncation just stops greedy. Weighted selection takes
O(m') comparisons by using a median by number of remaining keys as
pivot, totalling the weights on either side and recurring on at
most half the keys. [Counts determine the basis](COUNT_REPAIR.md#from-counts-to-answers).

Consequently for any fixed 0 < δ ≤ 1/2 the
[repeated-key target](../boundaries/KEY_WINDOW.md) O(v^(1−δ)m^δ)
on extreme grouped ranks suffices for all grouped ranks. When
v ≤ m² the chosen W gives m' = O(m). Otherwise sorting m keys
already fits the target. The reverse implication is immediate.
For ordinary inputs W = 1 works and the extension stays ordinary.

## Halving survives the quota

Let g be an integer submodular estimate for half of F. Normalise
and [clip](HALF_COUNTS.md#clip-the-function-before-seeing-its-answer)
first so it is monotone without increasing absolute marginal error
on any order. Use the integer submodular estimate

    q(S,T) = min(⌊R/2⌋, g(S) + Σ_{i in T} ⌊wᵢ/2⌋).

For every joint order with old subsequence π and b new keys,

    ‖ΔQ − 2Δq‖₁ ≤ 2 (‖Δπ F − 2Δπ g‖₁ + b + 1).

Indeed before truncation the two nonnegative streams differ in
absolute sum by at most the old error plus b. Write P,N for the
sums of positive and negative parts of the difference. After
cutting the streams to their first U,V units respectively, the
new sums p,n satisfy

    max(p,n) ≤ max(P,N) + |U−V|.

If both streams are cut, whichever hits its cutoff first cannot
increase its own excess. At the cutoff key it has at most the old
excess if only that stream is reduced, and afterwards it is zero.
When both are reduced at the same key, at least one direction of
excess cannot grow. The other direction is bounded by p−n = U−V.
If only the first stream loses mass then p ≤ P and p−n ≥ U−V.
The other case is symmetric. Here U = R and V = 2⌊R/2⌋.
This argument works separately on each order, including under
a prior. Compare [projected variation](../adaptive-tests/PROJECTED_VARIATION.md).

Conversely any halving of Q restricts to one of F at no greater
absolute error by appending the banks. Thus the o(v) version of
[approximate halving](HALF_COUNTS.md) is equivalent on all grouped
ranks and on extreme ones. As v/m grows, v'/m' also grows and
v' ≤ 3v. For a fixed error fraction the restriction may cost a
factor three.

## A concrete separation

Use the bipartite family of [parity drift](../lower-bounds/PARITY_DRIFT.md)
and append the banks to its hard prior. Here R = v/2, v' = 2v.
Any rounding with submodular corrections before and after division
restricts to the same type on the old keys. Its expected absolute
error is at least (1/32 − o(1))v'. There is no preliminary split
into two nonzero normalised monotone integer submodular summands.
For signed splits the same conclusion holds modulo modular terms.
This leaves open schemes that round many modular terms separately,
since their rounded values need not be modular.

Yet a single integer submodular helper has o(v') error on **every**
order by [selecting old edge terms](UNIFORM_HALF.md) and applying
the quota above. The useful decomposition is inside the truncation.
This suggests looking for inexpensive presentations using hidden
variables even on extreme rays. The construction gives no procedure
for finding such a presentation on arbitrary inputs.

[Lean](../../LinearMatroid/ExtremeExtension.lean) verifies the
tightness arithmetic, the scale and recovery equations for integer
summand values, the mixed-set step and the scalar cap bound. The
set construction, passage to those equations, real-valued argument
and comparison reductions are written proofs.
