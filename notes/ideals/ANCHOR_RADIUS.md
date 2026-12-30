# One comparison per outsider is minimax against full slot information

[The same tests](../projections/FACE_SURPLUS.md#exact-value-after-the-anchor-tests) also yield an optimal contraction and deletion for the half-rank score.

[Adaptive full anchor queries](ANCHOR_GAME.md) have exactly the deterministic prediction power of asking membership bits of a hidden basis.

Let C be m anchors in known cheap-first order. Every other label x
has a permitted interval [lₓ,uₓ] of slots, numbered by how many anchors
precede it. The intervals may be full. Allow all orders satisfying
these constraints. Predict membership in the minimum basis of an
arbitrary matroid on these labels, with strict prices. Charge one error
per wrong bit, including the anchors. Predictions need not be bases.

**Theorem.** One nonadaptive comparison per outsider suffices to attain
the optimal worst-case expected error of **any** predictor given every
outsider's exact slot for free. The predictor is deterministic.
Even conditional on any outcome of the chosen comparisons, revealing
all the slots cannot reduce the conditional minimax error.

In fact let D be the largest number of membership bits that change
between two orders having identical slots for every outsider. The
optimal error is exactly D/2. The two witness orders can agree on the
anchor bits too. This is a lower bound only when comparisons between
outsiders are forbidden. Extra order constraints among outsiders retain
the upper bound but can break the lower bound.

For two complementary bases and full intervals, the answer is exactly

    (number of outsiders − number of split anchors)/2,

with splits defined by the [two-copy projection](../projections/HALF_VOTES.md).
Thus the [earlier prediction bound](../projections/FACE_VOTES.md) is
sharp for **each fixed anchor order**. We can attain it without learning
that order if we solve the two-copy problem on the anchors instead.

## Find a boundary for each outsider

Write U for the outsiders. In slot t contract the anchor prefix and
all expired outsiders (uₓ < t). Restrict to the active outsiders, add
the expired labels back as loops and the future ones (lₓ > t) as
coloops. Call this rank rₜ on U. These matroids form a chain of
quotients. A rank gain at a later slot is also a gain earlier, since
for a label active at both times its conditioning set only grows.
For a future label the earlier gain is automatic and an expired
label never gains. Sum over additions to get the quotient inequality.

Use the [largest minimisers](../exchanges/FLAG_RADIUS.md) Pₜ of

    2rₜ(P) − |P|.

They are nested increasing, contain all expired labels and exclude
all future labels. Add a free matroid at −1 and all loops at m+1.
Then P₋₁ is empty and Pₘ₊₁ = U. Form layers Tᵢ = Pᵢ − Pᵢ₋₁ for
i = 0,…,m+1. For 1 ≤ i ≤ m attach anchor i to layer i.

**Prediction.** In Tᵢ predict exactly the outsiders Yᵢ cheaper than
anchor i. Take Y₀ empty and Yₘ₊₁ = Tₘ₊₁. Predict the anchor itself
if it raises rank over all preceding layers together with Yᵢ.
Singleton tests with known results cost nothing. The comparisons
are now finished.

## Price each outcome exactly

On T = Tᵢ use ranks a,b obtained from rᵢ₋₁,rᵢ respectively by
contracting Pᵢ₋₁ and restricting to T. Write Y = Yᵢ. The **exact
conditional error** is the sum over layers of

    eᵢ(Y) = |Y| − a(Y) + b(T) − b(Y).                         (1)

For the unconditional answer maximise these terms separately.
In a real layer Y must contain those expiring just before i and
exclude those first active at i. All other choices are free.
Indeed every member of T has lₓ ≤ i and uₓ ≥ i−1. Thus one can put
Y in the slot immediately before the anchor and T−Y immediately
after it. In a shared slot put the preceding layer's late group
before the next layer's early group. The same convention handles
the two end layers.

**Upper bound.** Take the direct sum K of the layer minors, each
contracting all earlier layers and retaining the attached anchor.
For the prediction Q the [face certificate](../projections/FACE_VOTES.md#a-prediction-certificate)
gives

    |Q △ G| ≤ r(E) + |Q| − 2r_K(Q)

against the true answer G. To see this, choose a basis saturating
every layer prefix and maximising its overlap with Q. An exchange cannot
bring in an earlier label and drop a later one, since earlier
prefixes are full. An exchange dropping a member of Q for an excluded label
in the same or a later layer cannot improve, by the ordered cutoffs.
Thus at least r_K(Q) predictions are true winners by the
[one-direction lifting argument](../exchanges/IMPROVING_CUTS.md#one-direction-is-enough-to-certify-a-block).

In a real layer a(Y) is its rank before inserting the anchor.
After insertion the rank left for T−Y is b(T)−b(Y). Indeed all
expired labels are in earlier layers or Y and no future label is
in the remaining group. If h is the anchor gain after Y, the layer
rank is a(Y)+h+b(T)−b(Y), its predicted size is |Y|+h and the
rank of the prediction is a(Y)+h. This gives (1). At each end
the calculation just omits the anchor.

**Matching lower bound.** At the special slot placement above the
early group is solved on the restriction of a to Y. The late group
is solved after contracting Y in b. The rank inequalities from
[the transition layer](../exchanges/FLAG_RADIUS.md#a-single-hard-distribution-for-all-guesses)
give, for every S ⊆ T,

    2a(S) ≥ |S|,     2b*(S) ≥ |S|.

Here b* denotes dual rank. These follow by adding S to the earlier
minimiser and removing S from the later one. The first inequality
allows two bases covering Y by matroid union. The second allows
two disjoint bases on the late group by applying the same statement
to the restriction of b* and complementing. Choose these pairs
independently in every group. Put the first basis first within each
group in one order and the second first in the other order. Group
prefixes are identical, so greedy realises every choice simultaneously.

The two answers differ on 2(|Y|−a(Y)) early bits and 2(b(T)−b(Y))
late bits, with identical anchor decisions. The triangle inequality
on these indistinguishable inputs proves (1) even for randomised
prediction with full slot information. It also gives the claimed
diameter formula, since the upper bound controls both ends of any
such pair.

## Full intervals and a closed formula

In a real layer of size t, (1) is at most floor(t/2) by the two
half-rank inequalities. With full intervals it attains this maximum
at Y empty. Indeed 2a(T) > t if T is nonempty by **largest** earlier
minimality, and 2b(T) ≤ t. One anchor can drop rank by at most one.
Hence b(T) = floor(t/2). Add r₀(P₀) for the initial layer and the
nullity of the last layer after contracting everything earlier.

When E partitions into two bases, r₀(P₀) = |P₀|/2. Dually the
last layer has nullity half its size. To see the latter, the dual
also has two complementary bases, so 2rₘ*(S) ≥ |S| for all S ⊆ U.
This says U minimises 2rₘ(S)−|S|, hence the last layer is empty.

Give each outsider one copy and each anchor two. Use the union of
two copies of the original matroid on parallel extensions. Contract
the single outsiders and run greedy on the anchor pairs. For anchor
prefix Cᵢ its rank after contraction is

    min over P ⊆ U of [2r(Cᵢ ∪ P) − |P|].

Indeed the union rank formula can include both copies of every
available anchor in its minimising set at no increase, and U itself
is independent in the union. The minimum is attained by Pᵢ. Thus
the greedy increment at i has the same parity as |Tᵢ|. It lies in
{0,1,2}, so odd layers correspond exactly to anchors winning one
copy. Summing gives the formula in the theorem. For an unsorted
anchor set the [face vote algorithm](../projections/FACE_VOTES.md#rounding-the-sample)
achieves this same bound with one projected solve and expected O(n)
further comparisons, all involving an anchor. Its prediction can
differ from the one here.

## What this changes

Even a perfectly sorted sample can leave an exact obstacle. On two
complementary bases, s anchors split at most s times, so the remaining
worst-case error is at least n/2−s. This holds after fixing **which**
anchors and their order, with unrestricted outsider slots. A sparse
fixed set alone cannot guarantee high accuracy. This is not a lower
bound against randomising the anchor set on a fixed input, learning
comparisons among outsiders or exploiting additional constraints.
The conditional formula can be used to choose which uncertainty to
attack next, and computing it uses no more comparisons.

## Verification scope

[AnchorRadius.lean](../../LinearMatroid/AnchorRadius.lean) checks the
ordering and layer accounting, half bounds, sharpness arithmetic,
parity and indistinguishability inequality. The earlier
[FlagRadius](../../LinearMatroid/FlagRadius.lean) and
[FaceVotes](../../LinearMatroid/FaceVotes.lean) files give the nesting
and lifting lemmas. Assembly of the matroid construction and the
two-base witnesses is a written proof.
[The exhaustive check](../../scripts/check_anchor_radius.py) tests
32,768 binary representations, 884,736 slot assignments and 1,966,080
orders. It also checks 1,500 seeded interval instances and their
unrestricted versions.
