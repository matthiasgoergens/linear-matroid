# One correction can cover many conflicting labels

In the [cyclic-flat pilot](LATTICE_PILOT.md) a label lost on one
meet and gained on another join may have to stay in every sample.
We can often sample all such labels together by changing the rank
cost of **cuts**, paying only the variation along one chain. There
is also a limit to this approach, witnessed by four crossing quotas.

## A comparison bound

Use the notation of the linked proof. The cyclic flats form a
lattice of height h. For a pair Z,W let D be the labels removed
from the intersection to form the meet, K those added to the union
to form the join, and σ the ordinary rank submodularity slack.
Partition the input labels into deletion labels A, contraction
labels B and k fixed exceptions. Write

    Δg = g(Z) + g(W) − g(Z ∧ W) − g(Z ∨ W).

Take an integer function g on the lattice and let t be the maximum
sum of absolute successive differences of g on a chain. Require

    (P−1)( |D ∩ A| + |K ∩ B| − Δg ) ≤ σ                         (1)

for all pairs, where H = 1 + log* n, L = ⌈H log₂(2H)⌉ and
P = L ⌈log₂(2L)⌉ for an n-label minor, n ≥ 2. Then for every
integer d ≥ 8 exact minimum basis selection costs expected

    O(n + ((h+t)d⁴ + k) P 4^⌈log_{d/4} L⌉)                     (2)

comparisons on every order. Thus h+t+k ≤ n/L^(1+η) suffices for
linearity for any fixed η > 0, taking d = 4·2^⌈√log₂(2L)⌉.
Only comparisons are counted. All data are unweighted. For instance
normalize g at the bottom and enumerate integer values in [−t,t]
for increasing budgets, stopping no later than the trivial cost of
keeping every label fixed.

The chain budget has a useful equivalent form. Assign a potential
p from zero to t with p(W)−p(U) ≥ |g(W)−g(U)| whenever U ≤ W.
In one direction telescope. In the other take the longest total
variation of a chain ending at the given element.

## Proof

Pin the cut interval using the original unmodified ranks as before.
At sampling factor 2 ≤ q ≤ P add (q−1)g(Z) to the sampled objective
at every cut Z. The same addition is made for every forced extension.
The fixed-visible-set submodularity difference is now at least

    σ − (q−1)( |D ∩ A| + |K ∩ B| − Δg ) ≥ 0.

The last step uses (1) if the bracket is positive and σ ≥ 0 otherwise.
Thus the normalized minimum still gives a matroid on occurrences.
The restriction and contraction identities are unchanged, since the
added cost is identical on both sides. The correction can have either
sign and need not be monotone.

Let U,W be successive greatest unit prefix witnesses, G the true
greedy basis, and Hₐ the uncorrected sample objective at empty less
the sampled mass of G inside the cut. Write J = Hₐ + (q−1)g.
The penalty decomposition and [credit proof](LATTICE_PILOT.md#error-without-a-matching)
apply with J in place of Hₐ. The penalty still vanishes at each unit
witness. For absolute count error e they give

    e ≤ 2 Σ_layers max_{U ≤ Z ≤ W} [J(U) − J(Z)] + J(top) − J(bottom).

Distribute the endpoint difference over the layers. For any choice
of Z in a layer, the deterministic correction to this whole expression
on that layer is

    (q−1)[g(U) − g(Z) + g(W) − g(Z)] ≤ (q−1)[p(W) − p(U)].

This also proves a pathwise bound using the **uncorrected** layer
maxima plus (q−1)t. For averaging, however, keep the corrected
maximizers. Uncorrected maxima may fail to move monotonically.

For fixed choices of Z the uncorrected mean drops are nonpositive
and the uncorrected endpoint difference has mean zero. The maximum
over tuples of the sum of corrected drops has the same centred
coefficients as before. Choose the greatest minimizers of J on the
layers. Since J is the corrected objective at visible set G up to
a constant, it is submodular. The oriented bits reward membership,
so the choices increase and their concatenated paths have at most
h strict changes. The [tilt estimate](PILOT_TILT.md#a-sampling-lemma)
therefore adds at most 3√(qvh) to the maximum mean sum of drops on
v live labels. Adding the endpoint mean and applying the potential
bound to the maximizing mean tuple gives

    𝔼 e ≤ 6√(qvh) + (q−1)t,
    expected bit mistakes ≤ 12√(qvh) + 2(q−1)t.

As before, a forced bit mistake costs at least q/2 copies and forcing
multiplies expected copy error by q. Fixed bits cost one per mistake.

Take q = min(P, max(1, floor(v/(576 h d⁴ + 4 t d²)))).
At h = 0 solve for free. At q = 1 solve exactly. Otherwise each
error term in the second bound is at most v/(2d²). The sample and
threshold tests cost expected O(v + (v/q+k)P), hence
O(v + (h d⁴ + t d² + k)P). Every recursive minor inherits the
same correction, and fewer live labels can only reduce the
left side of (1). The [repair recursion](../adaptive-tests/PILOT_THRESHOLD.md#3-adjust-density-on-the-successive-minors)
with four children and expected volume at most 4v/d, stopped after
⌈log_{d/4} L⌉ levels, gives (2).

## Two tests at height two

In both examples the cuts are empty, an antichain of proper sets,
and the whole ground set. We specify their ranks c and take the rank
of X to be min_Z [c(Z)+|X−Z|]. This is a matroid whenever the
difference Δc for incomparable cuts covers their intersection size,
by the fixed-set and joint submodularity argument above. To see
there are no other cyclic flats, any minimizing Z at a cyclic flat
X must equal X. A label of X outside Z would be a coloop in X,
and a label of Z outside X would be spanned by X.

**A single unit suffices.** Use the edges of the complete graph on
m ≥ 5 vertices as labels. The middle cuts are the vertex stars of
rank two, with total rank three. This is a quota matroid on edges,
distinct from the graphic matroid. Two stars intersect in one edge
and Δc = 1. Each star is cyclic and flat since deleting any edge
from it preserves rank two and adding any external edge gives three.
The bottom and top are cyclic flats as well. Every edge is lost by
its two endpoint stars and gained by two other stars. All pairs of
distinct stars have σ = 0. Thus the old condition fixes every label.

Take A to be all edges and g equal to one on nonempty cuts and zero
at empty. Then Δg = 1 on every incomparable pair and t = 1.
Even the additive term q−1 in the pathwise bound can be necessary.
Order the edges lexicographically starting at vertex zero. The
winners are 01, 02, 12. Sample just 03 and 14. No star contains
both, so q copies each have total corrected rank q+2. The target
is zero, the uncorrected drops vanish and the original endpoint
difference is three. The extra error is exactly q−1.

**Sometimes linear variation is necessary.** Take four disjoint
cells of even size b ≥ 2 arranged as a two-by-two square. The four
middle cuts are the rows and columns, each of rank 3b/2, with total
rank 2b. Here Δc = b covers every intersection. Each middle cut
keeps rank upon removing one label and gains one upon adding any
external label, and empty and full are cyclic flats. For a row
and column the intersection cell is D and the opposite cell is K.
The union has full rank so σ = 0.

Use the top row and left column, then the bottom row and right
column. These two pairs swap D and K. Between them they charge
every nonfixed label of two opposite cells exactly once, whichever
orientation it uses. For each middle cut Z the chain
through Z gives 2g(Z)−g(bottom)−g(top) ≤ t. Averaging for the two
cuts in a pair gives Δg ≤ t. Thus

    k + 2t ≥ 2b.

This is sharp at k = 0 by taking all labels in A and g equal to b
on nonempty cuts. In particular low height alone cannot make (2)
linear via this fixed lattice certificate. Both examples already
admit linear selection by [cyclic splitting](../structure/CYCLIC_SPLIT.md).
The lower bound applies only to (1), leaving open adaptive choices
of cuts and different pilot objectives.

## Checks

[Lean](../../LinearMatroid/PilotCorrection.lean) checks the variation
estimate over arbitrary layer choices, the defect inequality at every sampling factor
and the pair bound and the last budget arithmetic. The probabilistic and matroid reductions
are written arguments. The [star test](../../scripts/check_star_pilot.py)
checks both orders described in the script on five and six vertices
for q = 2,3, including all samples and the sharp example.
