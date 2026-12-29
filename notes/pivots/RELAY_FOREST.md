# Passing long searches through labels that stopped early

Suppose the exchange graph is a star. We need 20 bits of some
leaves' addresses but only two bits at the centre. If the star is
still connected at bit 19 we should pay for one bit there, even
though we stopped asking about the centre long ago.

This works on any matroid. It gives a way to select individual
branches of a tree of interval minors for optimisation, without
describing all the siblings we pass by.

## Arbitrary stopping depths

As in [anchored search](ANCHORED_FOREST.md) put an H-bit address on
each label, nondecreasing in the true order. Use a public prefix
code of length b for the demand vector j, where 0 ≤ j(x) ≤ H.
Demand zero means no search. The demand can depend on the input.
At depth d partition by the **true** first d bits and in each
part take the ordinary interval minor, contracting all earlier parts.
Count its components containing some x with j(x) ≥ d. Sum over
parts to get c_d. Include singleton components.

**Theorem.** The prefixes of lengths j have a prefix code of length
at most

    5n + b + 2 Σ_{d=1}^H c_d.

In particular we need no prefix-free condition on the requested
addresses. Paths through vertices with shorter demands, even zero,
count for connectivity. The
[earlier stopped-word bound](../prices/PRICE_DIFFERENCES.md#2-stopped-words-and-active-components)
deletes those vertices. In the star above it can pay for every
leaf separately at every later level. The graph can be the one at
a rank-one optimum.

If each next address bit is available by a comparison given the
preceding bits, a deterministic adaptive client can ask for them in
any order respecting this prerequisite. Apply the
[transcript simulator](../general/SPLIT_CODE.md#discount-a-completed-path-once)
with mass two to the negative code length. The demand vector is
the actual final depth of each search, recorded only for analysis.
The decoded prefixes replay every request. This gives deterministic
O(n + b + Σ c_d) comparisons, with no need to supply the demands or
any forest. Ordinary comparisons made by the client can be included
at additive cost by appending their answers. Condition throughout
on public information.

## The code

Send the usual [prefix forest](../general/SPLIT_CODE.md#counting-transcripts)
F in at most 4n bits. It spans the exchange graph inside every prefix
simultaneously. The graph itself can be dense. For a fixed public
graph with O(n) edges one can instead send a maximum spanning forest
for common prefix lengths as an edge mask. In either case root and
order the trees publicly. Write s(v) for the number of bits v agrees
on with its parent. These numbers are hidden.

Work from the leaves up. Define

    r(v) = max(j(v), max over children w of t(w)),
    t(v) = min(r(v), s(v))    for a nonroot v.

An empty child maximum is zero. At each nonroot send r(v)−t(v)
ones and a zero, followed by exactly the bits of v at positions
t(v)+1 through r(v), indexing from one. At a root send its first
r(v) bits. No lengths other than the unary fields are needed.
The decoder learns r and t bottom up before filling in any missing
digits. From a parent it can copy the first t(v) bits since the
parent has at least that many. This recovers all demanded digits
top down.

At level d keep edges with s ≥ d. Then r(v) ≥ d exactly when the
component of v **within its rooted subtree** contains a demand of
at least d, by induction. Every component touching such a request
has a unique highest vertex. This vertex contributes a literal
bit at d, either at a root or because the parent edge is cut.
No other vertex contributes there. Thus the literal count is
exactly Σ c_d. The unary ones repeat only nonroot literals, and
each edge needs one delimiter. This proves the bound.

If anchors with full addresses are supplied, first separate them
as in the [two-pass construction](ANCHORED_FOREST.md#two-passes-through-a-hidden-forest),
using just its first mask and rooting each anchored tree at the
anchor. Omit the root literals there. This costs at most n more
mask bits and charges only components missing anchors. No terminal
contraction or parity flags are needed with the d=1,…,H convention.

## Picking blocks from unrelated branches

Here is a use with **no sorted pivots**. Fix the actual optimal
basis G and any ordered full binary tree of the n true ranks as
leaves. Pad leaf paths on the right with zeros. At each node use
the components of its interval minor. A child component has exactly
one parent component because the fundamental graph restricts to the
induced graph. Different components of the same node may have
interleaved ranks.

In hindsight select any pairwise disjoint components U from any
depths, each with at most a labels. A single component is selected
at one occurrence only. Let

* m be the total number of selected labels,
* K count distinct **nonroot** component occurrences on the paths
  from selected components to their roots, including the selected
  occurrences themselves if nonroot,
* b pay for **one depth per selected component** under a public code
  given the tree and the unordered selected sets.

For a public budget B ≥ 0, one preparation in deterministic
O((n+B)/ε) comparisons achieves the following bound on the public
[row score](../certificates/ROW_BLOCKS.md) with size cap a, simultaneously
for all such selections with K+b ≤ B, even across choices of rank tree.

    max (retained rows − 35 suspended columns) ≥ m/2 − 35 εn.

No demand, price or stopping depth is sent for the other branches.
In particular a parent can split into thousands of components and
we can keep just one child. The [path toll](../prices/PATH_TOLL.md)
instead charges the split for all its children.

**Proof.** Send the rank tree shape in O(n) bits. Use F for the
padded paths. Mark selected labels, and mark those edges of F
internal to selected components. These two masks recover the sets
since F spans each component in its prefix. Now pay b and request
the depth of U in address bits at just its least-ID label, with all
other demands zero. The sum of the c_d is exactly K. Hence the
whole description costs O(n+B) bits. In particular we know the
interval containing each selected component, even if the selected
sets themselves give no clue to its position.

Take rows to be the winners in selected components. For each such
row x in U forecast the gap after the last rank in U's **interval**.
An exchange x → y with y outside U must leave the interval, since
otherwise its edge would connect y to U. It can only leave to the
right, by optimality. Give each column the largest forecast gap of
a selected row with such an external edge into it, default zero.
The masks and G identify exactly which edges count. Therefore

    rank(x) ≤ gap(x) ≤ gap(y) < rank(y)

on every external edge from a selected row, including those into
completely unselected branches. Other rows need no guarantee.
Enumerate the messages as a menu for [price search](../prices/PRICE_CHAIN.md).
It certifies all required edges except at ≤ εn exceptional labels.
Drop exceptional rows and suspend exceptional columns. All remaining
components meeting retained rows have size ≤ a. Repeat with reversed
tree in the dual, or include the two menus together with reflected
gaps. One polarity has at least m/2 selected rows. This proves the
claim, with unweighted maximisation over bases and retained sets.

**Consequences.** If on every minor a constant fraction of the
labels can be selected with constant a and K+b = O(n), choose ε
sufficiently small. The positive score and the half-sample reduction
of ROW_BLOCKS give exact expected linear comparisons. A simple
budget when the tree has height H is

    K + b ≤ Σ_{d=1}^H min(k, N_d) + k ⌈log₂(H+1)⌉,

where k sets were selected and N_d is the total component count at
depth d. The actual K can be much smaller than this bound.

On [record priors](../entropy/DECISION_PRICE.md) of diverging rate R,
let M be the maximum m with K+b ≤ B. If general solves on size a
cost at most L(a) comparisons per label in expectation, then

    E M / n ≤ 70 ε + O(((1+B/n)/ε + L(a))/R).

This follows by the simultaneous score bound in ROW_BLOCKS.
Thus if B = o(nR) and L(a) = o(R), even the **best union of paths**
captures only o(n) labels in expectation, by taking ε to zero
slowly. A proof that some choice always captures a positive fraction
would rule out those priors. The depth and path costs here remain
uncontrolled for general matroids.

## Verification

[RelayForest.lean](../../LinearMatroid/RelayForest.lean) defines the actual
bit string for one rooted tree. It proves unique decoding with
arbitrary trailing bits given only the shape and demands, and the
bit bound by the recursive count of active components. It uses the
equal-prefix convention. The [checker](../../scripts/check_relay_forest.py)
also tests a version with one extra flip bit per edge, using
connectivity one level earlier. It sends literals by level instead
of by subtree and computes the counts independently by union-find.
The graph construction, simulator application and row reduction
above are mathematical arguments outside this Lean module.
