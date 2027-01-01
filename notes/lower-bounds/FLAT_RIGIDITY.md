# The price of retaining all flat prices

[Retaining a minor](MINOR_HALF.md) can fail on symmetric copies even when another presentation admits accurate sampling.

The [coupled walk](../repair/TIGHT_WALK.md) charges the squared
chain variations B of the rounding directions. Every grouped rank
has a presentation using a minimum over flats. Could we introduce
auxiliary variables to split the rank price in that presentation?

**Obstruction.** On the flat lattice of a connected matroid of rank
R > 0, even an arbitrary further lattice lift of the rank price
forces B ≥ R² for independent rounding to even values. One direction
alone must have variation at least R. Under a natural normalisation
we also get large actual error. A different presentation of the
same visible function can have error at most one.

## What it means to retain a price

Let D be the lattice of flats, with intersection and closure of
union. Let L be any finite lattice with a surjective meet- and
join-preserving map π onto D. Suppose

    min { A(P) : π(P) = Z } = r(Z)

for every flat Z, where A is submodular on L. Additive constants
are immaterial. The first claim concerns a single real direction f
such that A+f and A−f are both submodular.

**Rigidity lemma.** There is one interval [b,t] independent of f
retaining all the stated minima. On every minimiser P in this
interval,

    f(P) = f(b) + λ r(π(P))                                    (1)

for a scalar λ depending on f. In particular no monotonicity or
integrality assumption on f is needed.

### Clamp the endpoints

Call a pair of flats tight if the sum of their ranks equals that
of their meet and join. For any minimising lifts P,Q of a tight
pair, their meet and join also minimise in their respective fibres.
Indeed the two lower bounds by rank sum to the submodular upper
bound. The slack of A is therefore zero, so that of f must be zero
by testing both signs. Comparable pairs are always tight.

Let b be the greatest optimum over the bottom flat and a the least
optimum over the top flat. These exist by the same uncrossing.
Put t = b ∨ a, an optimum over the top. For any optimum P,
(P ∨ b) ∧ t is an optimum in the same fibre. This uses only
comparable pairs downstairs. Inside [b,t] the bottom optimum is
unique by greatestness. Any top optimum there dominates both b
and a and hence equals t.

Every flat Z has a tight complement W. Extend a basis of Z to a
basis of the matroid and take the closure of the added elements.
Their ranks sum to R and their union spans. Submodularity forces
their intersection to have rank zero, hence it is the bottom flat.
Fix a minimising lift Q of W in the interval. For every minimising
lift P of Z there, the two uncrossed optima must be b and t. Thus

    f(P) + f(Q) = f(b) + f(t).

So f is constant on the restricted optimal fibre. The same argument
works for any submodular target on any lattice in which every
point has such a tight complement.

### From fibres to one scalar

Subtract f(b). The induced function on flats is additive on tight
pairs in the sense of the meet and join identity, by uncrossing
again inside the interval. In particular its value on a flat is
the sum of its singleton-closure values over **any** basis of the
flat. Add the basis elements one at a time. Each new atom has
bottom meet with the previous span and raises the rank by one.

Deleting any one element from a circuit gives a basis of its
closure. Comparing two deletions equates the corresponding atom
values. Connectivity propagates equality to every element, proving
(1). A one-element coloop satisfies (1) directly. For a disconnected
matroid the same proof gives one scalar per nonloop component.

## Independent parity rounding

Let all corners A + Σ σᵢ fᵢ, σᵢ ∈ {−1,1}, be submodular and have
even integer differences between states. Averaging over the other
signs gives the two hypotheses on each direction. Test the difference
from b to a restricted optimal lift of any atom. At every corner

    1 + Σ σᵢ λᵢ ∈ 2ℤ.

Flipping one sign shows each λᵢ is integral. Some λᵢ is nonzero.
By (1) that direction changes by at least R in absolute value from
b to t, giving B ≥ R². This includes directions that are themselves
neither monotone nor submodular.

For the full grouped presentation one can even allow perturbations
of the entire joint cost. Suppose a lift maps onto the product
of visible subsets X and flats Z, preserving meet and join, and
the central fibre values are

    r(Z) + |E_X − Z|,                                          (2)

where E_X collects all labels with keys in X. Restrict upstairs to
the sublattice over X empty to obtain the obstruction. If the
visible full rank R is odd, the tight dimension k in the coupled
walk is at least one on every order. Otherwise at the centre all
directions vanish on every tight state, including the chosen empty
and full prefix minimisers, contradicting parity of their difference.
So the bound based on √(kB) cannot give o(R) here.

### When the actual error is also large

Suppose the perturbations change only the lifted rank price, with
the outside count in (2) left unchanged. Suppose also b remains
globally cheapest for empty visible input at every corner. This
holds, for example, if the price is a sum of nonnegative terms
vanishing at b and rounding keeps all coefficients nonnegative.

For at least half the signs, 1 + Σ σᵢ λᵢ ≤ 0 by symmetry and oddness
of the signed sum. At full input try t, whose outside count is zero.
Its corner price is at most that of b. The projected endpoint gain
is thus at most zero, versus R at the centre. The total absolute
increment error on every order is at least R on this event. The
expected error is at least R/2. This conclusion needs the extra
assumptions. The variation obstruction above does not.

## A separation at high multiplicity

For m ≥ 2 take the uniform matroid of rank R = m²+1 on 2m²
elements and replace each element by two parallel copies. Give
each of m keys exactly 2m whole pairs. This connected matroid has
v = 4m² labels and every flat is cyclic, since every included
element has its parallel mate. All outside counts are even. The
obstruction therefore applies to the cyclic-flat formula too.
Take m even for the odd-rank assertion about k.

But the grouped rank is simply min(R,2m|X|). The integer helper
min(⌊R/2⌋,m|X|) gives total error at most one on every order.
Thus the difficulty lies in insisting on preserving the flat prices.
The original optimisation problem here is just weighted selection.

The proof does **not** apply to arbitrary lifts of the visible
function. In particular mapping a subset of labels to its closure
preserves joins but can fail to preserve meets. Even replacing D by
the Boolean lattice of label subsets changes the question. Nor does
the proof rule out choosing an approximate central objective.

[Lean](../../LinearMatroid/FlatRigidity.lean) verifies uncrossing
and constancy in complementary fibres with unique endpoint optima
for rational values, and a parity identity. The clamping, matroid
and variation arguments are written proofs.
