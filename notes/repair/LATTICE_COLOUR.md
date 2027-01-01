# How many alarms can a lattice chain colour?

[A coupled walk](TIGHT_WALK.md) overcomes the rank-two obstruction after projection for every fixed visible order.

[Short projected paths](CHAIN_PROJECTION.md) handle prices on a
product of long chains. Here the price can live on **any finite
lattice**, including a nondistributive one. We charge its height
and restrict the terms being rounded. The number of states and
the number of maximal chains can be arbitrarily large.

## A sharp dimension bound

Let L have height h ≥ 1, counting strict steps. An alarm has a
threshold a below the top, possibly the bottom. It fires when an
increasing path from bottom to top first leaves the set of states
≤ a. Assign a sign to each step and give each alarm the sign of
its firing step. Allow every path and every choice of signs.

**Theorem.** A list of thresholds is shattered (every colouring
is possible) exactly when no two disjoint nonempty sublists have
equal meet. The largest possible VC dimension at height h is
**2h−1**.

Indeed the first firing in a sublist occurs exactly at the first
exit from below its meet. Equal meets prevent colouring one whole
sublist red and the other blue. Conversely, suppose a desired
colouring has both colours still waiting. The two remaining meets
are distinct. One is not below the other. Advance to that one,
which is above the current state, keeping all its own colour waiting
and firing at least one of the other colour. Repeat until only one
colour remains, then go to the top. We can refine any step into
smaller steps of the same colour.

For sharpness, reverse the lattice of subsets of a (2h−1)-set of
size less than h with the full set adjoined. Use the singleton
thresholds (for h = 1 use the bottom). Before reversal, two
disjoint nonempty lists of singletons cannot have the same union
unless both unions are promoted to the top, requiring 2h elements.

## The parity argument giving the upper bound

Work dually with joins of n = 2h nonbottom elements. Suppose
no two disjoint nonempty lists have equal join. A nonempty signed
subset of the indices gives two joins x,y from the plus and minus
parts, taking the empty join to be bottom. They are different.
Label it by the sum of their heights, with sign determined by
comparing x and y in a fixed total order. Heights here are longest
chain lengths up from bottom.

* Magnitudes lie between 1 and 2h−1 since only the top has height h.
* Flipping all signs reverses the label.
* Under signed inclusion the magnitude never falls, and equality
  forces both joins unchanged. Alternating label signs along a
  chain therefore force strictly increasing magnitudes.

Here is a direct parity proof that some chain of length n has
alternating label signs. For each k from 1 to n, consider maximal
chains of signed subsets on the first k indices, from size one to
size k, with index k positive in the final subset. The number with
alternating label signs, starting either way, is odd.

At k = 1 there is just one. For the induction count incidences
where deleting one member leaves alternating signs starting
positive. In an alternating chain exactly one endpoint works.
In a nonalternating chain the number is even. A successful deletion
must eliminate the only equal adjacent pair, and either member of
that pair gives the same sign word. Equivalently the deletion
recurrence in [Lean](../../LinearMatroid/LatticeColour.lean)
computes this parity directly.

In the other direction a shortened chain missing any size below k
has two completions by switching the order of two additions. If it
lacks size k but already uses index k, it has two completions by
choosing the missing index's sign. Only chains on the first k−1
indices have one completion. Among those chains, the number
alternating starting positive equals the previous induction count.
Indeed antipodal pairs of alternating chains have one starting
positive and one with index k−1 positive at the end. Thus the
incidence count is odd. At n this requires n different positive
magnitudes, a contradiction. This is the signed-subset parity
argument behind the octahedral Tucker lemma.

## Uniform rounding on a lift

Let a finite joint lattice of height H have a projection onto
visible subsets preserving meet and join. Write a joint objective

    A = 2C + Σᵢ fᵢ,

where C is any integer submodular cost and the N terms fᵢ are
monotone binary-valued submodular costs, each either increasing or
decreasing. Drop constants. Minimise over the fibre of each visible
set to obtain F. There is a subcollection giving

    g = fibre minimum of C + Σ_kept fᵢ,
    max over visible orders ‖ΔF − 2Δg‖₁ = O(√(HN)).             (1)

In fact the bound holds **before projection**, on every joint
chain. Repeated equal terms can be paired exactly so N need count
only leftovers. An additional visible modular term costs at most
one per visible coordinate by rounding its coefficients separately.

For increasing terms the zero set is a downset closed under join
by submodularity. It is precisely the ideal below a threshold.
On a full chain each term contributes one unit at its firing step.
For independent fair signs σᵢ, the absolute variation of Σ σᵢ fᵢ
maximised over chains equals the maximum of Σ σᵢ wᵢ over the
colourings w above, by choosing each step sign. Decreasing terms
use the dual lattice, and we can add the two bounds.

For detail, on l sampled indices the number of restricted sign
vectors is at most Σ_{j≤2H−1} binom(l,j). The usual deletion
induction splits the restrictions by their last sign. Count their
union once and their intersection once, observing that the
intersection has dimension one lower since either last sign works.
This gives exp(O(H log(2+l/H))) possibilities. Apply the
[packing and signed-sum argument](UNIFORM_HALF.md#counting-distinguishable-restrictions)
with unit ranks. In normalised Euclidean distance, M vectors at
separation ε are distinguished by O(log(M)/ε²) random indices
with positive probability, giving log M = O(H log(2/ε)).
Summing over dyadic resolutions costs O(√(HN)) in expectation.
Take a signing attaining this bound and keep its positive terms.

Finally interpolate between A and twice the chosen objective.
At each visible prefix use the greatest minimiser, which exists by
closure under join. These form a chain by uncrossing. On each
affine piece the derivative of each projected increment is the
corresponding change of the signed sum on that chain. Integrate
as in [short paths](CHAIN_PROJECTION.md#project-along-short-paths).
Extending chains at both ends can only increase absolute variation.
This proves (1) without any product representation of the lattice.

## A grouped matroid consequence

Let m keys label v elements. Use the [cyclic-flat lattice](../projections/LATTICE_PILOT.md)
of height h. Suppose every element can be assigned to one of two
sets, A or B.

* For A, containing the element is preserved by meet.
* For B, omitting the element is preserved by join.

Write z for membership of an element in flat Z and x for the bit
of its key in X. The rank of the labels of X is the minimum over
Z of r(Z) + Σ x(1−z). Rewrite the summands as

    A      (1−xz) − (1−x)
    B      (x OR z) − z.

The first parenthesis for A is decreasing binary submodular since
its zero set is a filter. The OR for B is increasing binary
submodular since its zero set is an ideal. The remaining price
p(Z) = r(Z) − |B ∩ Z| is submodular. Indeed the meet removes
coloops from the intersection and the join may add elements to
the union. The rank slack covers all removed elements, and the
subtracted cardinality costs at most that many.

If floor(p/2) is submodular, one integer helper on the keys has

    max over orders ‖ΔF − 2Δg‖₁ ≤ O(m + h + √((m+h)v)).

Apply (1) on the product of the visible cube and the flat lattice.
The residual p − 2 floor(p/2) is a bit and changes at most h times
on any chain, so the same interpolation proof applies. The visible
modular term costs at most m. The price test holds in particular
for even prices, or when a common basis fills every cyclic flat
and is assigned to B, giving p = 0 (the A/B tests must also hold).
This gives vanishing relative error when m+h = o(v). It allows
flats that split many groups. Unlike [strict lattice rounding](FLAT_SCALE.md),
the height charge here is polynomial. The orientation and price
conditions are genuine extra hypotheses.

## Why the binary assumption matters

At height two take a diamond with one atom a_U for every subset
U of N indices. Term i has bottom value zero, top value two and
value one on a_U if i belongs to U, two otherwise. Every term is
monotone submodular since any two distinct atoms sum to at least
two. For any signing choose U to be a larger sign class. On the
chain through a_U the **second step alone** has signed magnitude
at least N/2. Thus even rank two defeats the uniform pre-projection
argument on unrestricted lattices. This says nothing against
rounding a different presentation or bounding only the projected
answer. In particular it does not settle [general halving](HALF_COUNTS.md).

Lean checks the sign-word deletion parity, the strict height step
and the first-exit collision. The chain incidence count and the
rounding theorem are written proofs.
