# Deterministic linear comparisons by delaying packs and replaying the exchanges

[Simultaneous packs](../trees/SIMULTANEOUS_PACKS.md) prepare a tree for hidden
comparison requests in O(n log(2+k/δ)) comparisons, sharp for this
guarantee. [Approximate circuit ranks](../trees/NEAR_CIRCUITS.md) use this
to allow extra rank in overlapping groups.

[One basis change restores missing exchanges](../exchanges/PIVOT_CUBE.md).
Worst greedy disagreement bounds the loss in any ordered paired minor
additively. The changed labels route all restored pairs in the original
fundamental graph with explicit restrictions on their positions.

We can dispense with the nearby matroid in the
[interface argument](INTERFACE_CORNERS.md). No interface tables,
soft heaps, random sampling or basis verification oracle are needed.

**Theorem.** Put the labels of a matroid on the leaves of a subcubic
tree. Suppose every edge separates at most k pairs in an ordered
paired minor, as defined below. An exact minimum basis takes

    O(n log₂(k+2)) deterministic weight comparisons.

In particular the bound is linear for bounded k. A weaker condition
on the sum of the widths of a few cuts at each scale also gives
deterministic linear comparisons. Break ties publicly. All structural
work, even finding the layout by exhaustive search, is free.

We build a cheap approximation to the order. The first pass never
looks at the matroid. The second pass runs greedy once and uses
the exchange graph of that **same basis** all the way back down.
We certify individual rejections, so the remaining problem is just
a minor. We need no bound on the displacement of an individual item.

[Charging only improving exchanges](PACK_THRESHOLDS.md) gives an
expected bound sensitive to the actual price order. It can be linear
even when every layout has paired width proportional to n.

## What a cut measures

For a cut A,B let p(A,B) be the maximum length of an ordered list of
pairs (xᵢ,yᵢ) in a minor on exactly those labels, with xᵢ in A and
yᵢ in B, such that contracting all earlier pairs makes the current
pair parallel nonloops. Both transversals are bases and corresponding
prefixes span the same flat. The orientation of any pair can be
reversed. See [paired minors](RECIPROCAL_WIDTH.md).

Here are three equivalent ways to compute p.

1. Across all bases take the longest triangular list of exchange edges
   xᵢ → yᵢ from basis members in A to outsiders in B. Require xⱼ → yᵢ
   absent for j > i. Indeed contract the other basis members and
   delete the other outsiders. The remaining exchanges are induced.
   Each yᵢ is spanned by x₁ through xᵢ but needs xᵢ. Conversely lift
   the x basis of a paired minor by scanning contractions first,
   then the x's, y's and deletions. Single exchanges in the minor
   lift since every minor basis spans the same set over the
   contractions. The prefix flats give the missing triangle.
2. Take an ordered partition into slices. In each part contract all
   earlier parts and delete all later parts. Maximise the number of
   slices with positive connectivity across A,B. Each such slice
   contains a circuit crossing the cut. Contract all but a crossing
   pair in that circuit and delete the rest of the slice. The
   [simultaneous slice lemma](FLAT_PACKING.md#preprocessing-slices)
   preserves all these choices in one minor. Conversely put the
   contracted labels of a paired witness first, then the pairs,
   then the deleted labels.
3. On a growing chain of sets, count disjoint steps adding an x from
   A and a y from B that become parallel nonloops over the current
   set. Other steps are free. This is the preceding witness with
   skipped labels interspersed or collected at the ends. Thus a
   subset dynamic program suffices.

The parameter never increases on minors. Duality preserves it by
reversing the slices and complementing the basis. It is at most
ordinary connectivity λ = r(A)+r(B)−r(E), by evaluating on the
witness minor. It is also at most 2w+1 for the
[split width](SPLIT_WIDTH.md) w. In the witness minor a prefix of
half the pairs leaves connectivity at least ⌊p/2⌋ both before and
after contracting the prefix. The reverse estimates can fail badly.
Take a direct sum of two rank-m uniform matroids on 2m labels each,
with half of each summand on each side. Then λ = 2m and w ≥ m,
but p = 2 since each complete bipartite exchange component can
supply at most one diagonal entry.

## Stability under rank error

Let J be any other matroid on the same labels. Put d equal to the
oscillation of r_M−r_J, its maximum minus its minimum on subsets.
On every cut we have

    p_M + 1 ≤ (2d+1)(p_J + 1).

Take a paired witness in M. Apply the same contractions and deletions
to J. Oscillation cannot increase since the rank differences are just
restricted and translated. Group successive pairs into batches of
2d+1. In each such slice the M ranks of either side and of their
union all equal 2d+1. Slice connectivity is the sum of the ranks
of the prefix extended separately by each side minus the ranks of
the prefix and of the full extension. The corresponding J expression
can drop by at most 2d, by pairing each positive term with a negative
one. Every complete batch therefore has positive connectivity in J.
The ordered slice characterisation gives p_J ≥ ⌊p_M/(2d+1)⌋.

For example a submodular table tree on single labels with b bits per
edge has p ≤ b. Apply the [separator implication proof](INTERFACE_CORNERS.md#why-there-are-few-cuts)
at an arbitrary basis, which is optimal in some order. Each rectangle
can contain only one diagonal entry of the triangle. Labels internal
to the tree may be put on separate leaves by passing their membership
as one bit with a large penalty for disagreement, splitting a vertex
of degree four by duplicating an incident interface if needed. More
explicitly, move two original edges to a new empty vertex and copy
both sets of bits back to the old vertex with equality penalties.
This uses at most 2b bits on the new edge.

Thus bounded oscillation from a bounded-interface rank gives a direct
deterministic linear algorithm without solving the proxy even once.
For growing d the [earlier transfer](INTERFACE_CORNERS.md) can be
sharper in expectation. It also works with p_J ≤ k on a subcubic
layout in place of the table hypothesis. Solve J by the algorithm
below, and bound changes on each component with three boundary edges
by 3k using the triangular lists in that proof. This gives expected
O(n (log₂(k+2)+C(d+1))) for C the general worst expected rate per
label on at most d+1 labels.

## The algorithm for any nested partitions

At the start every pack is a singleton. Its key is its label's weight.
Take successive partitions of the labels into blocks, each partition
coarsening the preceding one. At stage j starting at 1, in each block

* sort the current packs by key,
* concatenate consecutive pairs of packs, leaving an odd last pack
  alone, preserving all internal orders,
* use the **last** label of each new pack as its key.

Thus every key is the true maximum in its pack. Save each block's
list of new packs. Finally sort the remaining packs globally by key
and read each in its internal order. Run greedy to get a basis F.
Draw x → y for every x in F and y outside F with F−x+y a basis.

Initially retain all outsiders. Replay stages from last to first.
The following operation uses zero further weight comparisons.

* For each block and each winner x outside it, find the **first**
  new pack of this block containing a retained neighbour of x, if any.
* Drop from consideration all retained outsiders in the packs so
  identified. Apply the drops simultaneously within the stage.

The retained outsiders at the end are all genuine losers. Dropping
a target from consideration means leaving it for the next problem,
never deleting it from the matroid on this evidence.

### Why replay works

Conceptually, after every stage there is a total order by current
pack key, breaking ties by internal position. We only actually learn
the last of these global orders. Maintain that every incoming edge
to a retained outsider goes forward in the current order. This holds
at the top by greedy.

Undo one stage and take an edge x → y to a surviving target. Within
a block the order has not changed. If x lies outside y's block,
there was a retained neighbour z of x in a strictly earlier new pack
of that block. Otherwise y's pack would have been charged. Hence

    old key(x) ≤ new key(x) < new key(z) < old key(y).

The middle inequality uses the invariant before the drops and the
fact that different blocks have distinct keys. The last uses sorted
concatenation in y's block. It is immaterial whether z itself remains
retained. This proves the invariant down to the true order. Each
surviving y is spanned by its cheaper exchange neighbours, so it
cannot win. This reasoning does not require F to remain optimal
at any intermediate step.

### Paying for the first packs

Choose one witnessing edge xᵢ → yᵢ for each charged pack, in pack
order within a block. No later witness xⱼ was adjacent to yᵢ since
yᵢ was still retained at the start of the stage. This is precisely
a triangular list. The proof uses a single basis at every level.

If blocks are components after removing a set D of tree edges,
assign each witness to the first removed edge toward its exterior
source. For each oriented edge the target component is fixed and
the assigned subsequence is triangular. Thus at most 2∑_{e∈D} p_e
packs are charged in total, with no degree condition on components.
At level j each pack contains at most 2^j labels. The loss in the
number of certified losers over all stages is at most

    ∑_{j≥1} 2^(j+1) ∑_{e∈D_j} p_e.                         (1)

It suffices to use the widths in the original matroid, even in a
recursive minor. One could instead bound the total using only
triangles present simultaneously in one basis.

## Scheduling bounded widths

Work on m live labels, orienting the current minor so its corank
is at least m/2. Reverse the order when dualising. At each size
t_j = 32(k+1)8^j < m independently cut at most m/t_j tree edges
leaving fewer than 2t_j live labels per component. Root at a leaf
and cut off a residual subtree as soon as it reaches t_j labels.
Residual children each have fewer than t_j labels. Empty regions
cause no problem. Take D_j to be the union of these cuts at j and
all **larger** scales. This enforces nesting and

    |D_j| ≤ (8/7)m/t_j.

Stop just before the first t_j ≥ m and sort the remaining packs.
By (1) the loss is at most

    (16/7) m k / (32(k+1)) ∑_{j≥1} 4^(−j) < m/4.

Let N_j count packs after stage j, N₀ = m. There are at most
1+|D_j| nonempty blocks, so

    N_j ≤ (N_{j−1} + 1 + |D_j|)/2.

Multiplying by 2^j and summing gives N_j = O(m/2^j).
Stage j costs O(N_{j−1} log₂(2t_j)) comparisons by ordinary sorting.
The final global sort fits the same bound at the first omitted j.
Summing gives O(m log₂(k+2)). Delete the certified losers, solve
the remaining minor and undo the orientation. At least m/4 labels
disappear. The geometric sum proves the theorem.

## Allowing large widths on some edges

Here is a version requiring only the original tree. Suppose at each
integer size 2 ≤ t < n there is a cut set of O(n/t) edges giving
components of at most 2t labels, with

    ∑_{cut e} p_e ≤ C n / (log₂ t)^(1+δ),       δ > 0 fixed.

Then deterministic O(n) comparisons suffice. Choose
1/(1+δ) < γ < 1. On m live labels use

    D = D₀ (n/m)^(1/(1+δ)),    t_j = ⌈2^(D 2^(γj))⌉.

Stop before t_j ≥ n. As before take unions of all coarser cuts.
Their total width at j is O(C n D^(−1−δ) 2^(−γj(1+δ))).
Consequently (1) is at most m/4 for sufficiently large constant
D₀. Their number is O(m/8^j), since for large D₀
D 2^(γj) ≥ log₂(n/m) + 3j at every j. Thus N_j = O(m/2^j)
again. Including the last sort, comparison cost in this pass is

    O(m D ∑_{j≥1} 2^((γ−1)j)) = O(n^(1/(1+δ)) m^(δ/(1+δ))).

This sums to O(n) over geometrically shrinking m. The cuts can
depend on the scale and cross each other in the sense of giving
nonnested partitions before refinement. They must belong to one
tree for the union argument.

## Checks

[Lean](../../LinearMatroid/DelayPacks.lean) verifies the reverse invariant
through arbitrarily many stages from the local key inequalities,
the triangular witnesses and the final rejection test from spanning.
It also checks the perturbation, volume and progress arithmetic.
The layout, scheduling and structural claims are written proofs.
[Python](../../scripts/delay_packs.py) implements one pass. Run
`python3 -B scripts/check_delay_packs.py` for all 40,320 orders of Vámos,
1,000 binary examples and larger uniform and paired instances.
The tests also check the surviving edges and every charged triangle.

## Limit for binary and other bounded-line classes

There is a converse to p ≤ λ when one excludes a fixed long line
in M or its dual. If either excludes U(2,q+2) as a minor, q ≥ 2,
then on every cut

    λ + 1 ≤ (q+1)^p.

In particular, bounded maximum p on a subcubic layout is equivalent
to bounded branch-width on binary matroids. This restriction concerns
the maximum, leaving open the usefulness of the aggregate bound (1).
Without the exclusion, uniform matroids separate these parameters
even after optimising the layout. A subcubic tree has a balanced
edge (walk toward a side bigger than two thirds until there is none,
then take the largest branch), but p is at most one on every edge.

**Proof.** Dualise if necessary so the line exclusion holds on the
dual. Reduce to a minor in which each side is a basis of size
r = λ. Indeed, from side A contract a basis over B, and from B
contract a basis over A. The chosen sets are jointly independent
since the first is independent over all of B and the second is
independent. Both sides now span, the remaining rank is λ, and
we may restrict each side to a basis.

Induct on r. Rank zero is immediate and for rank one we have a
crossing pair. At rank r ≥ 2 the dual has rank r on 2r elements.
Contract r−2 independent elements there. Of the r+2 labels left,
let L be the number of nonloops and a the largest parallel class.
Then L ≤ (q+1)a. The nonloops outside this class are a cocircuit
in the rank-two contraction, hence a circuit in the original
two-basis restriction. Its size L−a is positive and it must cross
the cut since each side is independent.

Use that circuit as the first slice. After contracting it, both sides
still span the remaining rank r' = r+1−(L−a). We have

    r+2 = L + (r+2−L) ≤ (q+1)(a + r+2−L) = (q+1)(r'+1).

Restrict each side to a basis again. By the slice characterisation
the residual parameter is at most p−1. Apply induction to conclude.
This uses the [short circuit argument](LINE_STAIRCASE.md) with the
additional requirement that the circuit cross the specified cut.

[Lean](../../LinearMatroid/DelayPacks.lean) checks the numerical induction
step. [The cut checker](../../scripts/check_paired_cut.py) compares the slice,
parallel-pair and triangular exchange tests on all 128 unoriented
Vámos cuts and 600 binary cuts, including the binary inequality
on the latter.
