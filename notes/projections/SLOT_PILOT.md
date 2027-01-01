# Sample both jobs and private slots

[Sampling on cyclic flats](LATTICE_PILOT.md) removes the common basis assumption when each label admits a consistent sampling direction, and allows a separate charge for exceptions.

The [height bound](PILOT_TILT.md) needed a good forecast and a
compatible ordered partition. Here is an order-independent condition
under which neither is needed. It survives taking arbitrary minors
in the algorithm, even though the original basis need not survive.

## Result

Take a bipartite graph between jobs A and slots B. There is one
label per vertex. A job can use any adjacent slot. A slot label is
a private job that can use only its own slot. Independent sets are
the labels simultaneously assignable to distinct slots. Write h for
the maximum number of strict inclusions in a chain of unions of
job neighbourhoods, including the empty union.

For any n-label minor of this matroid and any integer d ≥ 8, exact
minimum basis optimisation costs expected

    O(n + h P d⁴ 4^⌈log_{d/4} L⌉)                                  (1)

weight comparisons on every order, with H = 1 + log* n,
L = ⌈H log₂(2H)⌉ and P = L ⌈log₂(2L)⌉. Assume n ≥ 2 and use public
tie breaking. Structural work is free. Taking d = 4·2^⌈√log₂(2L)⌉
gives expected linear comparisons for h ≤ n/L^(1+η) for each fixed
η > 0. The graph can be much larger than the minor. No private
labels need remain in it.

**Intrinsic version.** Take a matroid M with a basis B satisfying
|B ∩ Z| = r(Z) for every cyclic flat Z. Then (1) applies to M
and its minors with h the cyclic height of M. The basis can be
found by unweighted search. There is no hypothesis on the order
of the labels or on tightness of the unknown optimum.

To see this, use A = E−B and neighbours of a equal to the members
of B exchangeable for a. Any independent set extends to a basis
and can be assigned by basis exchange matching. Conversely, for
any cyclic flat Z, its B members span it. The fundamental circuit
of each a in Z−B therefore uses only slots in Z. A matchable set
obeys every cyclic flat quota and hence is independent. For the
last implication, a dependent set contains a circuit and violates
the quota on its closure.

For X ⊆ A take the closure of the union of the fundamental circuits
of X, with the empty union allowed. This is a cyclic flat and its
trace on B is exactly N(X), the union of the neighbourhoods.
Indeed that union of circuits spans and is spanned by N(X).
Conversely every cyclic flat Z equals the closure of N(Z−B).
Otherwise a slot of Z outside this neighbourhood would be a coloop
in the restriction to Z, since the remaining labels are spanned by
the other slots of Z. These maps preserve inclusion in both directions,
proving the height claim.

The [capacity breadth algorithm](../adaptive-tests/PILOT_BREADTH.md)
already handles just the public jobs with h neighbourhood increases.
Applying it literally with the private labels present can charge
one increase per slot, even for a complete bipartite graph. The
point here is to keep arbitrary private prices while charging only
changes of unions of **public** neighbourhoods.

## The original cut space works in every minor

Call Z = (U,V) closed when U ⊆ A, V ⊆ B and N(U) ⊆ V. Use Z also
for U ∪ V. A minimum cut in the assignment network gives rank

    r(X) = min_closed Z [ |X−Z| + |Z ∩ B| ].

In a minor let C be contracted, D deleted, and E the v live labels.
Suppress live loops and coloops first, recording their answers and
deleting them. For X ⊆ E the rank is the following minimum minus
its value at empty, initially with all aᵢ = 1.

    f_X(Z) = |Z ∩ D ∩ B| − |Z ∩ C ∩ A|
             + Σ_{i ∈ E ∩ B ∩ Z} aᵢ + Σ_{i ∈ X−Z} aᵢ.            (2)

This follows by expanding r(C ∪ X). A contracted private label gives
a constant, and a deleted public job contributes nothing. No
independence of C is required.

A canonical cut satisfies V = N(U) and U = {i ∈ A : N(i) ⊆ V}.
Normalize any closed cut by first shrinking V to N(U), then growing
U to every job supported there. This is monotone, never raises
(2) and maps any interval between canonical cuts into itself.
In particular a strict change of a canonical cut changes V.

For unit coefficients choose the greatest minimizing cut and then
normalize. These choices Z_X increase with X, by uncrossing and
monotonicity of normalization. Indeed including a label adds the
nonincreasing term 1_{i outside Z}. Pin cuts to the interval
[Z_empty,Z_E] **before** changing coefficients. This preserves every
original rank. Every live label lies in Z_E−Z_empty, since one
inside the bottom would be a loop and one outside the top a coloop.
Both endpoints are computable without comparisons. Use the pinned
domain throughout the rest of this call.

## A pilot with opposite treatments of the two sides

Independently set aᵢ = q with probability 1/q and zero otherwise.
Here q ≥ 2 is integral. Minimize (2) and subtract the new minimum
at empty. This gives a monotone integer submodular function of X
with increments between zero and aᵢ, by joint submodularity and
partial minimization. Use its symmetric occurrence matroid with
q copies of each retained key. Equivalently allow each occurrence
in X to contribute one to the outside term. The unit increments
then give an ordinary rank function. Greedy uses consecutive
occurrences with public ties.

For each label predict one if its count **with its own coin forced
on** is at least ceil(q/2). Solve just one sample. For a missing
public job, the old sample is the restriction of the forced problem,
so use the [threshold primitive](../adaptive-tests/PILOT_THRESHOLD.md#1-a-threshold-primitive-independent-of-the-presentation).
For a missing private label the old sample is the **contraction**
of all q added occurrences. Indeed including all of them contributes
q whether the slot is inside or outside the cut. Subtracting the
value at the contracted set cancels this constant. In the dual
the old problem is now a restriction. Complement the solved basis,
reverse the order including ties, and test the (q−ceil(q/2)+1)st
copy in that order. Negate its answer. Each external query can have
a different extension. The solved restriction is shared on each side.

As in the threshold primitive, for q ≤ P the sample solve and both
batches cost expected O(v + vP/q) comparisons. There are v/q sampled
keys in expectation. The two batches each cost expected O(v), using
concavity on the sampled size. This is where charging for every
private slot as an independent resource type would lose the benefit.

## Error by matching in the layers

Fix the actual greedy basis G on E. Write

    Hₐ(Z) = |Z ∩ D ∩ B| − |Z ∩ C ∩ A|
             + Σ_{i ∈ E ∩ B ∩ Z} aᵢ − Σ_{i ∈ G ∩ Z} aᵢ.

In (2) subtract the target Σ_{i ∈ X ∩ G} aᵢ. What remains is Hₐ
plus a nonnegative penalty for live losers in X outside Z and live
winners outside X inside Z, weighted by aᵢ. For every prefix X the
original minimizing Z_X has zero penalty. In fact an included
label outside Z_X must raise rank when added to X minus itself.
An excluded label inside Z_X cannot raise rank after X. These
facts follow by reusing the same cut and imply the claims by
diminishing returns. Hence H₁ is constant on this chain and minimal
there, since at X = G the penalty vanishes everywhere.

For successive distinct cuts T,W on this original chain define

    Zloss = Σ_layers [ Hₐ(T) − min_{closed T ⊆ Z ⊆ W} Hₐ(Z) ].

Let e be the total absolute error of the sampled counts against
aᵢ times the true bits. Then

    e ≤ 2 Zloss + Hₐ(Z_E) − Hₐ(Z_empty).                        (3)

Here is a direct proof. In a layer W−T the modular coefficients of
Hₐ are nonpositive on jobs and nonnegative on slots. View their
magnitudes as demands and capacities. Match as many demand units
as possible to adjacent slots inside this layer. The unmatched
demand is exactly the layer loss by the capacitated matching cut
formula. A new job's neighbours are all in W, and those already in
T are free in the layer minimization. The unused capacity is the
loss plus Hₐ(W)−Hₐ(T).

Reduce both magnitudes to their matched amounts. The corrected
function is minimized on the entire original chain. Indeed in any
closed cut containing a matched job the paired slot is present too,
and at each chain member both endpoints occur together or neither
does. The pinned bottom contributes a constant. Make the same
modular correction to (2). Every prefix now attains its corrected
minimum at Z_X by zero penalty, so its increments are exactly the
target counts. Restoring one unit at one coordinate changes the
vector of increments by at most one in absolute sum. This follows
from [projected variation](../adaptive-tests/PROJECTED_VARIATION.md#1-a-contraction-theorem)
or directly because the effect of a unit increase is nondecreasing
along the prefix chain and lies in [0,1]. The closed cuts form a
sublattice, which suffices for uncrossing. Summing all unmatched
units proves (3).

## Why only h changes are charged

The endpoint difference in (3) has mean zero. Write Zloss as the
maximum over one cut per layer of the sum of drops. For fixed cuts
the mean drop is nonpositive. The random centred terms are q times
centred bits multiplied by membership of the label in its layer's
chosen increment Z−T. Only live winning public jobs and live losing
private slots contribute. Use the retention coin for the former and
its complement for the latter, so the coefficients are positive.

Choose the greatest layer minimizers and normalize them. They move
monotonically with these oriented bits, since raising one bit rewards
including its label. Along an
increasing path of bits, concatenate the successive canonical cuts
for each layer in layer order, inserting layer endpoints. This is a
single increasing chain of canonical cuts. Every strict change
requires a strict increase of the union of job neighbourhoods.
Thus there are at most h positive own responses along the path.
No count of private slots enters.

The [tilted sampling lemma](PILOT_TILT.md#a-sampling-lemma) with
δ = 1/q now yields 𝔼 Zloss ≤ 3√(qvh). Therefore 𝔼 e ≤ 6√(qvh).
Forcing a label's own coin multiplies its expected count error
by q and a wrong threshold prediction costs at least q/2. Thus

    expected wrong live bits ≤ 12√(qvh).

Use the [same repair recursion](PILOT_TILT.md#bounded-private-groups-sharing-arbitrary-resources)
with h in place of t and block size one. For h = 0 no job has a
neighbour and the answer is free. Otherwise choose q capped by P
and at least one as there, using an exact solve at q = 1. The four
children are minors represented by additional contractions and
deletions in the **same graph**. This proves (1).

## Checks and scope

[Lean](../../LinearMatroid/SlotPilot.lean) proves canonical normalization,
monotonicity, interval preservation, detection by the slot trace and
the constant cancellation. [The finite check](../../scripts/check_slot_pilot.py)
enumerates all two-by-two graphs, minors and orders, skipping live
loops and coloops as specified. It checks 13,632 pilots at q = 2,3
for (3), the canonical layer minima and both extension identities.
The matching, probability, decoding and recursion proofs are written.

The intrinsic version needs a common basis filling every cyclic flat.
For example, truncate the direct sum of four parallel pairs to
rank three. Each pair is a cyclic flat, and no basis can fill all
four pairs. Thus having low height alone is a genuinely
different hypothesis. Whether (1) holds for arbitrary matroids with
h their cyclic height remains open here.
