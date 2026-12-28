# How much can the neighbours predict about a cut?

[A prefix rank test](FRONT_CUT.md) strengthens this approach by
restricting the predictor to one simultaneous set of competitors.

A [shared boundary](SHARED_BOUNDARY.md) can make it expensive to
compute all regional answers in their separate hypothetical orders.
Instead, use **one legal completion per cut** to bound the change in
a common basis. The algorithm need never compute these completions.

Fix any matroid and the transitive order P of known comparisons.
Let R(A) be the [range](CHAIN_RANGE.md) of the number of winners in
A over linear extensions. Let G be the [possible-exchange graph](../exchanges/SWAP_COMPONENTS.md).
Write D for the largest number of new winners in one independent
advance. Each label has an old and a weakly earlier position, and
choosing either position independently for each label must always
give a strict order extending P. The gain compares all new positions
with all old positions.

**Colour bound.** Properly colour G. Form A by including each colour
class independently with probability 1/2. Then

    D ≤ 2 E R(A).

The bound is independent of the number and sizes of colour classes.
For disjoint freely ordered pairs of parallel elements, one rank per
pair, D equals the number of pairs. The range counts pairs separated
by A, so equality holds for every proper colouring.

The sufficient condition in [changing the basis](../general/KEY_FLOOD.md) now
applies with E R(A) in place of D. With H = 1 + log* n, it would
suffice on every minor to spend expected O(n) comparisons to obtain
a transcript and a proper colouring with

    E R(A) = O(n / (H log₂²(2H))).

This includes expectation over the preparation, on each true order.
Colours need not be chains. We do not know how to achieve the bound
in general. All searches for colours and cuts are unweighted.

## The more general bound

Give A any law invariant under complementation. For each y let e(y)
be the minimum error probability in predicting its membership bit
from the bits on its neighbours in G, using a **nondecreasing**
Boolean function. Constants are allowed. Then

    sum of the D smallest e(y) ≤ E R(A).                       (1)

In particular if all errors are at least ε, then D ≤ E R(A)/ε.
An exceptional set of t labels increases this last bound by at most t.
For the colour bound a vertex's fair bit is independent of the entire
vector of neighbour bits, so e(y) = 1/2.

This is an alternative to [cut prices](CUT_PRICES.md). It requires
more than pair separation, but avoids a square root factor in the
number of cuts. For example, choose either of the two sides of a
balanced 2-versus-2 split on four vertices, uniformly over all six
choices. On a complete graph every bit is determined by its neighbours
yet every **nondecreasing** predictor has error at least 1/2. Indeed
conditioned on a positive bit, the neighbours have one positive,
versus two conditioned on a negative bit. Couple these by taking
prefixes of the same random permutation. More generally one may select
exactly half the colour classes uniformly for an even number of
colours. The same coupling proves the same bound.

## The loss map of one batch

Fix a batch gaining d labels W. Move only members of S ⊆ W, leaving
everyone else at the old position. Write B for the old basis. Each
moved label wins, since it has no more predecessors than in the
all-new order. Every stationary label can only gain predecessors.
Thus the new answer has the form

    (B − F(S)) ∪ S,          |F(S)| = |S|.

F is nondecreasing by diminishing returns. Put Y = F(W), so |Y| = d.
These victims can differ from the old winners lost when *all* labels
move. Crucially they are fixed before the cut is drawn.

For y in Y define the predictor

    f_y(A) = 1[y ∈ F(W ∩ A)].

This function is nondecreasing and depends only on the bits in
W adjacent to y. Indeed y stays put, and if these bits do not change,
all comparisons incident to y in G are unchanged. Apply
[local sufficiency](../exchanges/SWAP_COMPONENTS.md#exact-final-round) to the
two legal orders. Thus one common completion predicts every victim
bit at once. We may even use only neighbours that actually cross y
when they move.

## The accounting identity

Let L(A) count mistakes of these predictors on Y. Write B_A for the
basis after moving W ∩ A. Then

    L(A) = |Y ∩ A| + |W ∩ A| − 2|F(W ∩ A) ∩ A|
         = |Y ∩ A| − |W ∩ A| + 2(|B_A ∩ A| − |B ∩ A|).

Since both sets have size d and all bases have the same size,

    L(A) + L(E − A) = 2(|B_A ∩ A| − |B_{E − A} ∩ A|) ≤ 2 R(A).

Take expectations and then the largest batch to get (1). This
uses the true range of a single count, even though the predictions
are evaluated separately at each label. No union bound is needed.

## A finite optimisation over cuts

Give each complementary pair A, E−A a nonnegative weight w_A.
For every vertex y and every monotone Boolean rule on its neighbours
require that the weighted number of mistakes on both sides together
be at least two. Then

    D ≤ Σ_A w_A R(A).

This is a linear program. Its constraints include ordinary fractional
separation by testing the rule that copies a neighbour. To check all
rules for y, make two lists of the examples, one with y present and
the other with y absent. Join a positive example to a negative one
if the former's positive neighbours are a subset of the latter's.
At least one endpoint of each such edge must be wrong. Conversely
after removing a vertex cover, take the upward closure of the
remaining positive examples in neighbour-bit space. This satisfies
every remaining example. Thus minimum error weight is exactly
minimum weighted bipartite vertex cover. The test pairs of cuts
can differ at every y.

For one batch we may use the smaller graph from W to Y. In particular
for **any** partition, using fair whole-block coins, let m be the
maximum size of a matching of possible exchanges internal to blocks.
Then

    D ≤ 2 E R(A) + m.

To see this, take a minimum vertex cover of the internal edges
between W and Y. Its size is at most m by bipartite matching duality.
Discard the covered W vertices from the batch of promotions, replacing
W by W′. The victims shrink to Y′ = F(W′) ⊆ Y with |Y′| = |W′|.
Outside the covered Y vertices each remaining victim has a fair bit
independent of its remaining predictor inputs. Apply the identity
to W′ and charge both parts of the cover once.

## Correlated signs

Choose a unit vector v_x for each label. Include x if its dot product
with one common standard Gaussian vector is positive. Suppose for y
there is a unit direction h with

    h · v_y ≥ ρ > 0,       h · v_x ≤ 0 for every neighbour x.

Then e(y) ≥ arcsin(ρ)/π. To prove it, condition on the Gaussian
component perpendicular to h. As the remaining scalar increases,
y's bit increases and the prediction decreases. The conditional
error is at least that of the better constant, by nonpositive
covariance of opposite monotone functions of one variable.
The best conditional constant uses the sign of the projection onto
the part of v_y perpendicular to h. Its average error is the angle
between that part and v_y divided by π, by rotational symmetry, or
1/2 if that part vanishes. This proves the claim. Taking h = v_y
recovers the factor two whenever adjacent vectors have nonpositive
inner products. Different colours on orthogonal axes are a special case.

## Example where grouping matters

Use k rank-one pairs pᵢ,qᵢ and the two known chains of increasing p
indices and decreasing q indices. The possible winners are a prefix
of p and the complementary suffix of q. Thus D = 1 for k positive.
In fact a batch gaining two winners would realise all four patterns
on them, impossible on a chain of prefix choices. One gain is possible
by swapping the boundary pair. Independent label coins give expected
range Ω(√k) already from the two extreme answers. Instead give odd
p and even q one colour, the other labels the second colour.
This is proper and the two nontrivial colour cuts have range one.
The colour bound is exact. Here even a single separating cut works.
The example illustrates the distinction from independent label coins.

## Verification

[CutDecoding.lean](../../LinearMatroid/CutDecoding.lean) proves the
membership change, monotone dependence on neighbouring gain bits,
the obstruction from paired examples, the complementary error
identity, and the finite uniform-error implication directly as
`WitnessAnchors.cap`. Repeat cuts for integer weights, or clear
denominators for rational weights. The probabilistic specialisations,
matching allowance and geometric arguments above are written proofs.
