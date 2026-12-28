# Localising the rank defect to a cut

The [two-context algorithm](IDEAL_BLOCKS.md) works with a much smaller
parameter. Keep the comparison order P and the subcubic layout, with
directional triangular width b as there. For each layout edge e put

    kₑ = max r(I) + r(J) − r(I ∩ J) − r(I ∪ J)

over ideals of P such that I − J is entirely on one shore and J − I
entirely on the other. The common part is unconstrained. Set k = max kₑ.

**Theorem.** The deterministic cost for exact minimum basis is

    O(n log₂(2 + (b+1)k))    if k ≥ 1,

and zero for k = 0. More precisely, for s = max(1,k) it costs

    O(n (log₂(2+b) + C(s)))

where C is any nondecreasing general comparison rate per label, either
deterministic or Las Vegas in worst-input expectation. Free structural
work and public tie breaking as before. With no initial comparisons,
kₑ is ordinary matroid connectivity, by diminishing returns and the
choice of the two full shores. This gives no unrestricted linear bound.

For k = 0 any adjacent swap in any linear extension preserves greedy
decisions. Use the common cheaper prefix extended separately by either
of the two incomparable labels, and a tree edge separating them. All
extensions are connected by such swaps (bubble the desired first
element to the front and repeat). So run greedy on any extension.

## Why retirement needs care

A pair of live ideals with separated differences can lift to full
ideals whose differences cross back and forth over the cut. A retired
label between two live labels on the other shore may have to follow
them into the difference. We cannot simply apply kₑ to these lifts.

Instead keep the full comparison closure, and let L denote the live
labels. Retire only elements with fixed decisions. For every current
full ideal I, the rank equals the rank of its live trace in the
residual minor plus its count of retired winners. This is the
[prefix identity](IDEAL_BLOCKS.md#two-invariants). Consequently:

* The defect of any two full ideals equals the live defect of their
  traces. In particular it vanishes when either difference has no
  live label.
* Any pair of live ideals lifts by taking their full downsets. The
  full ideals remain ideals of the original P.

Fix a component of the tree after cutting edges in one round, with
d incident cut edges. Give its original leaves colour zero, and colour
each of the d exterior branches separately. The live part of colour
zero is the block W. We claim that for live ideals whose first
difference lies in W and second difference outside W, the defect is
at most

    R² k,       R = (d+1)(1+2bd).

### Few runs of colours

Every chain of the current full order changes colour at most 2bd times.
Each change crosses some incident cut. For a fixed cut and direction
the consecutive steps crossing it that way form a triangular list:
a later source cannot precede an earlier target. Its length is at
most b by [width preservation](IDEAL_BLOCKS.md#two-invariants), since
all comparisons paid so far stay inside the shores of every surviving
cut. This argument includes retired labels.

In any induced suborder assign a label the largest number of colour
changes on a chain ending there. Comparable labels have nondecreasing
levels, strictly increasing when their colours differ. Visit levels
in order, grouping by colour within each level. This gives at most
R monochromatic runs, with each completed prefix an ideal of the
suborder.

### A rectangle of ideals

Lift the two ideals to I,J. Start at H = I ∩ J and apply the run
construction separately to I − J and J − I. Let Xᵢ and Yⱼ be the
unions of their first i and j runs. All sets

    Zᵢⱼ = H ∪ Xᵢ ∪ Yⱼ

are full ideals, since the two differences are mutually incomparable.
Writing f(i,j) for their ranks, the original defect telescopes as

    Σᵢ,ⱼ [f(i+1,j) + f(i,j+1) − f(i,j) − f(i+1,j+1)].

A cell with either run entirely retired contributes zero by the
prefix identity. In every other cell the first run has colour zero,
and the second has the colour of one exterior branch. The edge into
that branch separates the **entire** runs, including their retired
labels. The two off-diagonal ideals therefore witness a cell cost
at most kₑ. There are at most R² cells, proving the claim. We only
pay for splitting into runs in the analysis.

## Comparison budget

Use the same two local solves and segment discovery as in
[the global version](IDEAL_BLOCKS.md#one-round). For each segment S
the ideals A ∪ S and U have differences S and U − A outside S,
respectively, with U − A entirely exterior. Thus there are at most

    (1+2bd) R² k ≤ 8 s (1+b)³ (1+d)⁵

survivors per component. This estimate can be wasteful at vertices
of high degree in the contracted tree. The following accounting
avoids any balancing assumption.

Use initial scale t₀ = s(1+b)³ and tⱼ = 2^j t₀. As in the
[coarsening schedule](IDEAL_BLOCKS.md#coarsen-and-repeat), take
the union of partitions' cut sets at this and larger scales. At
each nonfinal scale t the components have at most 2t original labels,
there are at most 3n/t components and their degrees sum to at most
4n/t. For d ≤ D = 2^(j/5), sum the display using

    (1+d)⁵ ≤ (1+D)⁴ (1+d).

This gives O(n 2^(−j/5)) survivors. There are at most 4n/(tD)
higher-degree components, so even keeping every label in them gives
the same bound. At the first t ≥ n solve the single block exactly.

Write m for a block's live size. Segment discovery costs
O(m log₂(2+2bd)). Use log₂(2+2bd) ≤ O(1+log₂(2+b)+j+d/2^j)
and Σ m d ≤ 8n. Each local solve costs O(1+log₂(2+b)+j+C(s))
per label by splitting with medians down to size s. Summing over
rounds uses only the convergence of Σ (1+j)2^(−j/5).

## Example with arbitrary hidden binary structure

Take independent binary coordinates e₁,…,eₘ and g₁,…,gₘ, m ≥ 2.
Write u = Σ eᵢ and v = Σ gᵢ. The columns are

* first layer, two copies of each eᵢ;
* second layer, the pairs gᵢ and gᵢ+hᵢ for arbitrary hᵢ in the
  e-space;
* two extra columns x = u+v and y = v.

Know only that every first-layer price precedes every second-layer
price. This promise can be checked with linear comparisons using two
extrema. There is no guarantee from this example if the check fails.
Keep each pair together as sibling leaves in a subcubic layout.
The comparison relation is one rectangle, so b ≤ 1.

On ideals, ignoring x,y, rank counts the pairs hit. Indeed as soon
as any second-layer column occurs, the whole e-space is present.
Adding x,y raises rank by between zero and two. Each cut separates
at most one pair. A pair contributes to the defect of the count
only when hit separately by the two differences and missed by their
intersection. Thus kₑ ≤ 1+4 = 5. The global defect is at least m
by taking opposite first-layer transversals.

All labels are in one [possible-exchange component](../exchanges/SWAP_COMPONENTS.md).
The first-layer copies can swap at the empty prefix. Over y and
one copy of every other e, x becomes parallel to either copy of the
missing e. Over the first layer x and y are parallel. Over the first
layer and all other g coordinates, y is parallel to either column
of the remaining g pair. All witnesses use available labels.
In particular no membership bit is fixed initially. Yet contracting
the plain g columns and deleting the first layer and x,y exposes
the arbitrary binary matrix with columns hᵢ as a minor. Thus a
promise about prices can make the comparison bound insensitive to
an unrestricted minor of linear size.

## Formal scope

[IdealCuts.lean](../../LinearMatroid/IdealCuts.lean) proves the survivor
bound for a segment directly from the local cut inequalities, a
bound h on colour changes along chains, the prefix rank identity
and the stated segment hypotheses. It constructs the run numbering,
lifts the two ideals, handles retired runs and telescopes the grid.
Use h = 2bd. Deriving that chain bound from the tree, producing
the segment hypotheses and prefix witnesses, and the overall
comparison accounting are written arguments.
