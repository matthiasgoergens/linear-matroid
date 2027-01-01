# How far does the optimum travel in a public order?

[Transferring forecasts across cuts](MASK_SCALE_TRANSFER.md) extends the layout area bound to trees and gives linear comparisons under a uniform budget over bases.

[Dyadic rectangle completion](TILE_PIVOT.md) gives linear expected
comparisons for representable matroids when one prescribed release
per level has linear area. The final optimum alone need not control
those releases.

[Random grid merges](GAP_MERGE.md) allow unbounded peaks on a
sparse set of gaps and give a way to choose cuts within windows.

[Recursive simulation](DEPTH_SCAN.md) gives linear expected
comparisons for every fixed maximum deficit, also reporting every
prefix basis.

[Retiring old winners](RETIRE_CUT.md) removes the iterated log-star
factor when every gap has deficit at most one, and recovers all
prefix answers in the same bound.

Take any layout of the labels of a matroid. It need not resemble
their price order. Write Aᵢ for its first i labels, G for the true
minimum basis (break ties publicly), and put

    dᵢ = r(Aᵢ) − |G ∩ Aᵢ|,       F = Σᵢ dᵢ.

Equivalently, scan the layout greedily ignoring prices, getting B.
Match the jth member of B to the jth member of G in layout order.
Each match runs to the right or stays put, since B fills each prefix
to rank. F is exactly the total distance travelled, by counting
matches crossing each gap. It can be small even if B is completely
wrong. For instance, put the more expensive label first in each
of a sequence of private parallel pairs. Then F = n/2 and B misses
every winner, regardless of how prices interleave across pairs.

**Theorem (comparison model).** Write h(m) = log* m, counting
iterations of the ceiling binary logarithm to reach at most one.
Let J(m) count iterations of **h itself** to reach at most two.
On every input, exact optimisation takes expected

    O(n (1 + J(n)) + F)

comparisons given the layout. No estimate of F is needed. In
particular bounded average deficit gives a factor of iterated
log-star, still unbounded. The same conclusion holds if a preliminary
algorithm spends expected O(n) comparisons to obtain a layout with
expected F = O(n). Use fresh coins after the layout is chosen.

Only comparisons are charged, and we use the written general
[optimisation](../general/FLOOD.md) and [repair](../repair/REPAIR_FRONTIER.md) bounds.
In particular on up to m labels we can repair any mask with e wrong
bits in expected O(size + p(m)e) comparisons, for p(m) = (1+h(m))⁴.
Indeed the general rate is O(H log²(2H)) for H = 1+h(m), and the
black-box repair calculation multiplies it by O(log(2H)).

## Why errors do not propagate down the recursion

For A ⊆ X ⊆ D consider the interval with A contracted and only
D−A live. Let W be its greedy answer in true price order. The
deficit of the cut X in this interval is

    r(X) − r(A) − |W ∩ X| = |W − X| − (r(D) − r(X)).

**Shrinking the interval around X can only decrease this number.**
Shrink D first. Existing winners in X survive, by diminishing
returns applied to their cheaper predecessors. Now enlarge A within
X. Winners outside X can only disappear, by the same argument in
reverse. Use the left expression for the first change and the right
one for the second. This works for any nested endpoints, even if
the cuts are chosen adaptively.

Split at X and concatenate the two optimal answers. On the left
the answer gains exactly the local deficit in winners, on the right
it loses exactly as many. Consequently solving any partition into
intervals and taking the union predicts the parent's answer with
at most twice the sum of the **original** deficits at the new cuts.
Just split one gap at a time and use the triangle inequality.
This specialises [additive refinement](../cuts/ZERO_FIRST.md) and controls
the same gaps again in descendants. Arbitrary minors arising inside
the black-box repair are never assumed to inherit the layout.

## A random grid at each scale

Start with size cap m = n. Above a sufficiently large absolute
cutoff, set p = p(m) and s = p²(p+1). In every current interval
cut the internal gaps in one uniform random residue class modulo s.
The pieces have length at most s, including at the ends. Recurse
on these pieces with common cap s. On return, repair the union of
the exact child answers in each parent. Below the cutoff sort.
Even a parent with no cut passes to the smaller cap.

Conditional on all coarser grids, each remaining gap is cut with
probability 1/s. Thus the expected price of the level is

    O(n + F p/s) = O(n + F (1/p − 1/(p+1))).

Every gap belongs to at most one parent. No independence between
gaps is needed. For sufficiently large m we have s < m and
h(s) < h(m), so the positive integers p strictly decrease. The
reciprocal differences sum to at most one.

To count levels, s is a fixed polynomial in 1+h(m). Hence
h(s) ≤ h(h(m)) + O(1) (two binary logarithms undo any fixed
polynomial for large arguments). The cap two steps later is at
most a polynomial in 1+h(h(m)), hence at most h(m) for large
enough m. Absorb smaller sizes into the absolute cutoff. This
gives O(1+J(n)) levels.

For a tunable version take an integer K ≥ 1, multiply s by K and
stop at max(absolute cutoff, K⁵), using the general solver there.
The bound becomes

    O(n (1 + J(n) + H_K log²(2H_K)) + F/K),    H_K = 1+h(K).

Indeed if K > p the next cap is at most 2K⁴ and we stop (small K
is covered by the cutoff). Otherwise the cap is still polynomial
in 1+h(m), so the same two-step argument applies whenever both
steps have K ≤ p. The reciprocal charges are divided by K.

## What remains

If the tight boundaries of constant-size blocks are given, just
solve those blocks. Here even the locations of the errors are
unknown. The open expense is visiting every label to repair each
level. Although the interval matroids are public once the grids
are drawn, the predictions for a level depend on the **answers**
one level down. Applying [joint repair](../repair/JOINT_REPAIR.md) to all
levels at once would require dealing with this dependency.

[Lean](../../LinearMatroid/LayoutSlack.lean) proves the nested deficit
inequality and the count of added winners from the rank interface,
the sum over offsets, and the reciprocal telescoping bound. The
randomised algorithm, asymptotics and black-box results above
are written arguments.
