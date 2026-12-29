# Interpolate whole splits and merges by sorting the uncertain labels

[Changing references](../cuts/REFERENCE_CHANGES.md) permits different
outside decisions at each atom and recovers whole trees without anchors.

The [minor walk](MINOR_WALK.md) charges one step per label whose
status changes. Here a step can split a million labels into blocks,
or join them back, for a cost controlled by the interaction across
the cuts. First we give a result allowing adaptive queries.

Use any matroid M on n labels and any one public basis B. Minimise
with a strict tie break. Put X = E − B. Write F(V) for the free
greedy basis on V after contracting B − V and deleting X − V.
A partition query returns the union of F(V) over its parts V.
This is a basis of the direct sum of the projections. It can be
dependent in M. For ordered slices whose prefixes are saturated
by B these are precisely the ordinary ordered minors, by the
[projection identity](../general/SEAL.md#1-describe-the-hidden-partition).

## One solved grouping buys every coarsening of an atom partition

Fix a partition into atoms P. An anchor is the answer for **any**
partition obtained by grouping the atoms. Given just this one
answer, we can prepare for **every** union V of atoms, including
unions chosen adaptively, in expected

    O(n + g log₂(2+g))

comparisons. Later requests for F(V) and whole partition queries
use no additional comparisons. Here g counts the labels that can
change their decision when their own atom is fully released and
**arbitrary individual** outside labels are released. Each is
counted once. No promise or supplied bound on g is needed.
Unweighted computation can be exponential.

For an atom P define

    L = P ∩ F(P ∪ X),    D = P ∩ F(P ∪ B).

Then L ⊆ P ∩ F(V) ⊆ D for every V containing P. In the left test
every outside row is contracted and all challengers are available.
At any internal label the greedy predecessor set can only shrink
when passing from that test to V. The reverse statement holds for
the right test. Thus D − L is exactly the variable set for arbitrary
outside releases. This is the [boundary bracket](../exchanges/EXCHANGE_BOUNDARY.md).
Both extremes are attained, possibly by releases that split atoms.
Write d(P) = |D − L|, so g = ∑ d(P).

**The anchor pays twice the gap, exactly.** In the lower test
predict just the anchor winners A inside P. For the upper test
use the reversed dual with reference X and predict just P − A.
Its actual internal winners are P − D by complementation.
Together the two internal symmetric differences total d(P) because
L ⊆ A ⊆ D. The external winner counts are

    |B ∩ P| − |L|,      |D| − |B ∩ P|,

by the two free ranks, and sum to d(P) again. The forecasts need
not have those ranks. [Uneven batch correction](../batches/BATCH_CORRECTION.md#a-second-bound-for-uneven-error-counts)
allows arbitrary sets, via a nearest basis. Run one batch per
polarity. Its charge per request of symmetric error t is
O(t (1+log₂ log₂(2+t))³), hence O(t log₂(2+t)), plus O(n) once
per batch. Sort all g uncertain labels together. In any asked V
contract the certified internal winners, delete the certified losers
and use that order on the rest. These simultaneous fixings agree
with the actual optimum, which therefore lifts unchanged.

More generally, an anchor with a wrong bits in total adds O(a log₂(2+a))
to the bound. Each wrong bit increases the combined errors by at most
two. With a fixed collection of regions the correction calls for
**all** regions share the O(n) charge. Each region can have its own
atom partition and anchor.

The sorting term can be necessary even for one uniform matroid.
Take rank h, with h dear rows B and h cheaper outsiders X. Make X
one atom and every row a singleton. Supply the answer for separate
atoms, namely B. Asking for X with the first j rows releases j
slots for the cheapest outsiders, for j from 1 to h. This sorts X,
and g = 2h. The input order within X is otherwise unrestricted.

## A tree of splits and merges

Now take a public offline tree of partition queries with q edges.
All parts ever used form a laminar family. An edge e replaces a
block by any partition of it or performs the inverse. Use the same
basis B throughout. Give the root answer and any forecast for each
other answer. Let kᵥ be the number of wrong bits at vertex v,
with zero at the root.

For a part P take its [cut load](../cuts/CUT_LOAD.md) s(P).
It counts the external winners in the lower and reversed-dual
tests when omitting the internal challengers of the respective
polarity. Thus d(P) ≤ s(P), since restoring challengers can only
remove external winners. Put

    wₑ = 1 + ∑ s(P) over the parts on the finer side replacing the block.

**Theorem.** All partition answers cost expected

    O(n + ∑_{e=uv} wₑ log₂(2 + wₑ + kᵤ + kᵥ))

comparisons on every order. Bounded loads per move and bounded
geometric mean of 1+k over **edge ends** suffice for linear cost
in n+q. Neither loads nor errors need be known. To learn the loads
run two uneven batches of the tests just given. The reference rows
of each test predict its basis with precisely as many misses as
external winners. This fits the bound. If public upper bounds on
d(P) are given instead, use those directly and omit this step.

### Interpolating a connected region

Take the inclusion-minimal parts occurring anywhere in the region.
They partition E and refine every state by laminarity. A part present
in every state keeps its anchor answer for free. Every other minimal
part occurs on the finer side of some move in the region. Indeed
follow a path from a state containing it to one without it. At
disappearance it cannot itself split by minimality. Thus the total
gap of the nonconstant atoms is at most the sum of move weights
in the region. Use the first result, omitting the constant parts'
tests. The anchor is any solved state in the region. This also
works when the region contains repeated copies of the same state.

### Allowing unequal weights

Replace e by a path with wₑ copies of its first endpoint, one
central transition, then wₑ copies of its second endpoint, meaning
2wₑ+1 edges with only the central one changing state. Use the same
forecasts on copies. Run the [random checkpoint construction](MINOR_WALK.md#buy-anchors-before-deciding-where-to-interpolate)
on this expanded tree. This uses only the public prediction at each
copy, a matroid basis request on a direct sum. Arbitrary subsets
can be rounded to nearest bases at a constant factor in error.

The proof there, independent of the interpolation method, gives
edge-disjoint anchored regions. Their sizes m satisfy

    E ∑ m log₂(2+m) = O(∑_{e=uv} wₑ (1+log₂(1+kᵤ)+log₂(1+kᵥ))).

The checkpoint calls cost O(n+∑ wₑ). A connected region with at
least two central transitions contains a full arm of length wₑ for
each of them, by following the path to another centre. These arms
are disjoint. Thus its gap is at most m. A region with just one
central transition may instead bill wₑ log₂(2+wₑ) to that edge.
Each centre is in only one region. Regions without transitions
simply copy their answers. Pool the endpoint tests after choosing
the regions, then sort each region's uncertain set separately.
This proves the stated comparison bound.

## Scope for optimisation

For two large blocks with a single improving edge across the cut,
both loads are at most one regardless of the block sizes. For
example use disjoint parallel pairs, one split across the cut,
with all other pairs internal. Repeated splitting and rejoining
need not pay for the many internal labels.

For a fixed legal [future tree](../general/FUTURE_TREES.md) one
lifted basis serves all ordered slices. Triggers may be made final
singleton parts of their blocks since their deletion preserves rank.
The result therefore accommodates these large transitions. The
adaptive coarsening result requires a known fine partition and one
anchor. The weighted theorem needs a schedule and forecasts before
its checkpoint calls. Small crossing covers only at changing
references need not supply small cut loads at a common lift.
The general comparison bound is unchanged.

[Lean](../../LinearMatroid/BlockWalk.lean) checks the one-sided
greedy implication, agreement outside the gap, exact error identity
and local accounting lemmas. The algorithm, laminar partition
argument, tree geometry and use of expected batch bounds are written
proofs. The [audit](../../scripts/check_block_walk.py) checks binary
and Vámos examples with fixed leaf reference, using direct scans
in place of the comparison subroutines.
