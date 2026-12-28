# Forecast fluctuations in the number of winners

The [one-bit forecast](MASK_SCALE.md) charges one unit when a block's
count changes. Here we get order √d units for a change proportional
to the block size d. We sample one basis and complete from another.
All experiments in this note use only the matroid and a mask law.

Write A for the mask, cᵢ = Pr[i ∈ A], f(B) = E rank(A) − c(B)
for fixed bases B, and dist(x,y) for the probability their A bits
differ. Let B,C be any two bases and put S = f(B)+f(C).

## A random completion that pays for all cuts

Fix 0 < p < 1. Retain B ∩ C. Take an independent rate-p sample X
of B−C. Complete it from C−B by greedy in decreasing c order, with
fixed ties. Call the result H. It is a basis since C spans, and

    f(H) ≤ S.

Indeed [multiple symmetric exchange](MASK_SWITCH.md#count-differences-pay-for-membership-differences)
moves X from B to C preserving both bases and their total score.
The resulting version of C is an available completion. Greedy can
only improve it and the other basis has nonnegative slack.

H is also a greedy scan of the entire matroid in the order common
part, X, remaining C, all others, with fixed internal orders. If
we redraw sample coins on just one side of a fixed mask, the order
on the other side does not change.

Use the [resampling argument](../rivals/SLACK_GRAPH.md#proof-by-resampling-synthetic-priorities)
on these independent coins, including dummy coins on unused labels.
For each x write hₓ(T) for the probability x changes from loser to
winner upon redrawing T. It is the expected conditional variance
given coins outside T, a coverage function by orthogonal product
expansion. Order other labels by **decreasing** distance from x.
Put weight wₓᵧ on y equal to the increment of hₓ in that order.
For every T excluding x the mass to T is at most hₓ(T), with
equality on initial segments.

For each fixed mask the outgoing weight in either direction across
it is bounded by its expected slack at H. Redrawing outside leaves
all inside winners in the fixed restriction optimum. Redrawing inside
leaves all outside winners containing the fixed contraction optimum.
The first bounds gains and the second losses, which equal gains in
expectation. Averaging over the mask gives

    ∑ₓᵧ dist(x,y) wₓᵧ ≤ 2S.                                   (1)

## A random radius

Take N centres at pairwise distances greater than 4R. At uniform
radius r in [R/2,R] form blocks from the closed balls D around these
centres plus one remainder. For each block independently take the
part of a fresh H on it, with union Z. Then

    E_r [rank(E) − E rank(Z)] ≤ 8S/R.                         (2)

To couple with H, keep each block's own coins and redraw all others
privately. The expected number of gains is ∑ₓ hₓ(outside block of x)
and dominates the rank deficit. For x at distance l from its nearest
centre, all labels outside its block have distance at least |l−r|
from x. For an inside x use the triangle inequality at its centre.
For a remainder x use the nearest-centre distance. Thus hₓ is at
most the routed mass at distances ≥ |l−r|, an initial segment. A
distance d enters with probability at most 4d/R. Apply (1).
The routing order is fixed before choosing the radius.

## The gain from a varying count

Fix a ball D of size d. Write Y=|H ∩ D|, μ(p)=E Y and
M_D(p)=min_l E|Y−l| over real l. For every fixed 0<ε<1 we have

    |B ∩ D| − |C ∩ D| ≤ ε d + C_ε √d ∫₀¹ M_D(p) dp.             (3)

To prove it differentiate the finite product expectation with respect
to p. The sum of the inside-coordinate derivatives, conditional on
the outside coins, is

    Cov(Y,J) / (p(1−p)),     J = |X ∩ D|.

This follows by differentiating each Bernoulli probability. Outside
derivatives are nonpositive since adding a sampled label outside D
can only remove a C winner in D. An inside flip increases Y by zero
or one, so μ′≤d everywhere. Indeed the new sampled element displaces
just one C element, by stable promotion.

In the conditional law write Y₀=Y−E Y, J₀=J−E J. We have
E Y₀² ≤ d by revealing the inside coins successively. Each increment
of the conditional mean has absolute value at most one and the
increments are orthogonal. Also E J₀⁴ ≤ 4d² by expansion, since
only fourth powers and pairs of squares survive. For any constant l,

    Cov(Y,J) ≤ 2T √d E|Y−l| + 2d/T.

Indeed on |J₀|≤T√d use E|Y₀|≤2E|Y−l|. On the tail apply
Cauchy–Schwarz and bound the truncated second moment of J₀ by
4d/T². Average over the outside coins using the same minimising l.
Integrate μ′ on [ε/4,1−ε/4], taking T sufficiently large depending
only on ε. The omitted intervals cost at most εd/2. Since
μ(1)−μ(0) is the count change, this proves (3).

## Forecast with an imperfect representative

Order the centres publicly. Let q_D be the minimum probability of
guessing the centre bit incorrectly given preceding centre bits.
Fix p,r. Put uᵢ=Pr[i ∈ H]. Start at E rank(Z). For each ball force
all its labels in or out according to its centre bit, adding u(D)
to the potential when forcing out. Leave the remainder random.
Predict the cheaper of the two increases.

With the other selected labels fixed at T, put l=rank(T ∪ D)−rank(T).
The random increment from D is at most min(l,Y). The two forcing
costs are nonnegative and sum to at least

    l + E Y − 2 E min(l,Y) = E|Y−l| ≥ M_D(p).

Independence of the block draws permits averaging this inequality
over T. Thus a mistake costs at least M_D(p)/2. At the end compare
with rank(A)+u(E−A). Every wrongly forced label adds at most one
to this upper bound, by the unit rank increment and 0 ≤ uᵢ ≤ 1.
Its probability of being wrongly forced is at most R. Untouched
labels contribute in expectation at most their u-mass outside A.
Subtracting the starting potential gives

    ∑_D q_D M_D(p)/2 ≤ S + rank(E) − E rank(Z) + R ∑_D |D|.     (4)

Only balls enter the sums. The count distributions in (3) and (4)
coincide because each block has the corresponding marginal of H.

## Integrated prices

Suppose q_D ≥ β, every maximum ball has size at most d₀, and
R=κβ/√d₀ for a sufficiently small positive constant κ. Assign

    aᵢ = E_r ∑_{D containing i} q_D / √|D|,     W = ∑ aᵢ.

Use only the balls, excluding the remainder. For any prescribed
τ>0 we may choose κ depending only on τ so that

    ∑_U |∑_{i∈U} aᵢ (1_B(i)−1_C(i))| ≤ τ W + C_τ S/R,          (5)

where U ranges over the disjoint maximum balls. Indeed take absolute
values inside the radius average. Apply (3) in both orientations,
multiply by q_D/√d and sum. The first term is εW. For the other
term use (4), integrated in p and averaged in r, and (2) in each
orientation. The distortion R ∑ d is at most κ ∑ q_D √d pointwise.
First take ε=τ/2 and then κ small enough. This proves (5) with no
dependence on the matroid or number of labels.

The [algorithm](BALL_PREDICTION.md) uses (5) to choose a collection
of small local comparison problems.

## Checks

[Lean](../../LinearMatroid/CountNoise.lean) checks the rank dispersion
inequality for finite weighted outcomes, the routed boundary charge
given pairwise probabilities, the signed gap accounting and the
cubic cutoff. The probability, differentiation and integration
arguments remain written proofs. [Exact small checks](../../scripts/check_count_noise.py)
enumerate sample subsets and verify the covariance identity, flip
directions, slack and forecast inequalities. The [grid tests](../../scripts/check_score_windows.py)
also exercise different widths on labels within the same block.
