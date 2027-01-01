# Pairing basis disagreements by the cost of separating them

[Log prices](../rivals/LOG_PRICES.md) give the sharp Θ(√k) loss for perfect pairings across k chains and a block predictor with the same dependence on k.

[Multiscale matching](../rivals/FULL_PAIRS.md) pairs the two shores completely
with O(log^(3/2)(2d)) expected splits per unit of slack on any matroid.

The [Gaussian cut bound](GAUSSIAN_CUT.md) uses the closest pair
across a cut. A single pair with identical signatures can make that
test vacuous. We can instead charge for a **matching** of close
pairs. This works even for partitions unrelated to the masks.

## A transport theorem

Take any two bases B,C and arbitrary masks Aᵢ. Give mask i any
vector vᵢ in a common Euclidean space. Put each label x at

    u(x) = ∑_{i : x ∈ Aᵢ} vᵢ,     d(x,y) = ‖u(x) − u(y)‖.

There is a bijection from B − C to C − B whose total distance is at
most

    D = √(2π) ∑ᵢ ‖vᵢ‖ λᵢ φ(Φ⁻¹(pᵢ/λᵢ)),                       (1)

where λᵢ = r(Aᵢ) + r(E − Aᵢ) − r(E), pᵢ is the average of the two
slacks r(Aᵢ) − |B ∩ Aᵢ| and r(Aᵢ) − |C ∩ Aᵢ|, and φ, Φ are the
standard normal density and distribution function. At pᵢ = 0 or
pᵢ = λᵢ the term is zero, including λᵢ = 0.

For equal-weight signatures, take orthogonal unit vectors. With
s the total slack of a basis and m the number of masks with positive
slack on at least one of B,C, we can alternatively take

    D = s √(4π ln m),                                         (2)

interpreted as zero for m ≤ 1. Each pair pays the square root of
the number of masks separating it. The bijection need not consist
of feasible basis exchanges.

### Proof

Take any real test function h on the labels with
|h(x) − h(y)| ≤ d(x,y). Give mask i random price aᵢ + ⟨vᵢ,Z⟩
for one standard Gaussian vector Z. The centred label scores
have increment variance d(x,y)². Apply the
[Gaussian comparison principle](GAUSSIAN_CUT.md#a-comparison-principle-for-matroid-bases)
to compare with scores g h(x) for a single standard normal g,
keeping the same deterministic mask offsets on both sides.

On the scalar side take B for g positive and C otherwise. Subtract
the average deterministic score of the two bases. The resulting
lower bound on the expected optimum after subtraction is

    (∑_{x ∈ B} h(x) − ∑_{y ∈ C} h(y)) / √(2π).

On the mask side the upper bound after subtraction is the sum of

    aᵢ pᵢ + λᵢ E max(0, −aᵢ − ⟨vᵢ,Z⟩).

Optimising each offset gives (1) after multiplication by √(2π),
exactly as in [the unequal-mask calculation](GAUSSIAN_CUT.md#unequal-masks-and-unequal-slacks).
This calculation only needs each marginal normal law. For (2)
use the inactive-mask limit and maximum bound there instead.

It remains to see why this pays for **one whole assignment**.
Let X = B − C, Y = C − B, skipping the empty case. Take an optimal
assignment and optimal assignment dual variables satisfying

    a(x) + b(y) ≤ d(x,y)       for x ∈ X, y ∈ Y,

with equality on assigned pairs. These exist by finite assignment
duality. Put h(w) = min_{y ∈ Y} [d(w,y) − b(y)] on the entire
ground set. This function is 1-Lipschitz by the triangle inequality.
For any assigned pair, h(x) ≥ a(x) and h(y) ≤ −b(y). Thus
h(x) − h(y) = d(x,y). Summing gives the claim.

### One random matching for many tests

For each potential pair x,y prescribe nonnegative charges qᵢ(x,y)
supported on the masks separating it, with ∑ᵢ qᵢ(x,y)² ≤ 1.
There is a distribution on bijections for which **simultaneously**
for every i,

    E ∑_{matched x,y} qᵢ(x,y) ≤ √(2π) λᵢ φ(Φ⁻¹(pᵢ/λᵢ)).

Indeed weight the tests by any nonnegative σᵢ summing to one and
use vᵢ = σᵢ eᵢ on orthogonal axes. By Cauchy–Schwarz the weighted
charge of each pair is at most its distance. Equation (1) bounds
the minimum weighted total by the weighted right side. Subtract
these targets and apply finite minimax. For example charge each
of l separating masks 1/√l when l > 0. The charges are specified
before choosing the distribution. This does not assert a single
deterministic matching satisfying all the inequalities.

## Using a few exceptions in the optimisation algorithm

For a partition into blocks, take any [locally maximal cut](LOCAL_CUT.md)
R,T of whole blocks. In any fixed synthetic order, move R first
stably to get basis B and T first stably to get C. Both are computed
from unweighted ranks. Earlier placement preserves winners, so

    X = B − C ⊆ R,   Y = C − B ⊆ T,
    |X| = |Y| = r(R) + r(T) − r(E) = k.

For t > 0 let ν(t) be the maximum matching size on X × Y using
only pairs with d(x,y) < t. Then

    k ≤ ν(t) + D/t.                                           (3)

At most ν(t) edges of the transport assignment are short and each
remaining edge costs at least t. In fact integrating k − ν(t)
over positive t gives a lower bound on the assignment cost by
integrating the number of long edges. One can upper bound ν by
a vertex cover even on all of R × T, independently of the scans.

For instance, in an equal-count layer of k₀ masks, suppose all
pairs across **different blocks** have Hamming distance at least
H > 0 except pairs incident to a set of b exceptional labels.
Local cut prediction then costs at most

    b + s √(4π ln(max(1,k₀)) / H)

misses. This permits splitting repeated signatures among blocks,
including to keep local solves small. With H of order log k₀ the
bound is O(b+s), with no constraint on the closest pair. Add the
ordinary [layer loss](MASK_LAYERS.md) across layers. Expected
misses at most n/24 and expected linear preparation and local
comparison costs on every minor suffice by [square repair](../repair/SQUARE_REPAIR.md).
Finding such a preparation universally is open. For a specific
known partition one can compute k directly for free. The use of
(3) is in proving guarantees for families of preparations.

## When the pairs must reverse order

The proof of (1) does not ensure [inversions](../exchanges/INVERSION_MATCH.md).
There is a separate partial result. Suppose B,C optimise orders P,Q
and d₀ = |B − C|. Contract common winners and delete common losers,
preserving both residual optima. On this reduced ground suppose a
common direct sum of local problems, of total rank d₀, has optima
B',C' under P,Q with total misses t against the two residual bases.
Then **at least d₀ − t disjoint genuine inversions** between B − C
and C − B lie inside blocks.

Indeed let l = |B' ∩ C'|. There are l common losers too. Each
common bit costs one mismatch against the complementary residual
answers. Each label reversed between the two answers costs two
mismatches. Hence t − l labels are reversed. Match the d₀ − l
disagreements by inversions inside the local problems and discard
pairs touching reversed labels. At most t − l pairs disappear.

For a single mask A take the restriction to A and the contraction
of A. Then t is at most the sum of the two original slacks. Common
fixings cannot increase either slack, and moving A first loses
exactly its slack. This partial matching need not come with a way
to extend it to a full inversion matching at the same cost.

## Checks

[Lean](../../LinearMatroid/MaskTransport.lean) constructs the Lipschitz
extension from tight dual witnesses for rational distances, transfers
a test bound to the assignment, and checks the short-edge and
discard arithmetic. Assignment duality, minimax, the Gaussian proof
and algorithmic applications remain written arguments.
[The checker](../../scripts/check_gaussian_cut.py) enumerates assignments on small
binary and Vámos instances with correlated prices and tests (1),
(2) where applicable, and (3) for three thresholds.
