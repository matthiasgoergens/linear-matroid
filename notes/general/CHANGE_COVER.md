# Recover signed changes by comparing a cover first

[Two witnesses for a lost winner](WITNESS_TRANSFER.md) transfer errors from approximate helpers and give a joint detection test for linear comparisons.

[Sampling a larger change cover](ANCHOR_COVER.md) removes the height term. Insisting on the original cover until a final batch can force sorting even for median selection.

Let M,N be matroids on n labels with a common unknown strict order
extending the comparison transcript P. Use cheap-first greedy and
public tie breaking. We want the signed membership vector

    d = 1_{G(M)} − 1_{G(N)}.

The [change graph](CHANGE_SCAN.md) has an edge for each pair that
can be swapped consecutively in a legal order and change d. At the
witness prefix they are parallel nonloops in **exactly one** of M,N.
Choose a vertex cover W of this graph, of size m. Write C for the
remaining labels. Neither of the individual swap graphs needs to
have W as a cover.

**Theorem.** Compare only labels of W in the first phase. From the
result we can name at most 2m individual comparisons of C against W
which recover d in **one final round**. No comparison inside C is
needed. The 2m is sharp. The first phase has expected cost at most

    O(m min{ log₂(2m), H log₂(2H+u) log₂(2+u) }),
    H = 1 + log* m,    u = h n/m.

Here h is one plus the maximum number of Hasse edges with both
ends in C along a path of the Hasse diagram of P. Thus h = 1 if
W also meets every Hasse edge. For m = 0 use any extension for free.
Structural search is unrestricted. The result is useful for a large
connected change graph, where the component scan might pay for
every label. For example with h bounded and n/m growing, the
second bound can be sublinear in n even with m far above n/log n.

The two separate greedy bits at a label can move together. We
therefore cannot assume the monotone sandwich in the
[one-basis cover theorem](../exchanges/FREE_SHORE.md) for d. A
difference can vanish at both ends of its range and be nonzero
strictly between them.

## 1. At most two events per core label

Write w₁,…,wₘ for the actual W order, initially just for analysis.
At x in C let l(x) be the index of its last W predecessor in P,
or 0. Let r(x) be the index of its first W successor, or m+1.
Always close P transitively. The feasible numbers of earlier core
labels are exactly the gaps l(x) ≤ j < r(x). Indeed one may add
the core order to P and insert x in any such gap without a cycle.

The value dₓ(j) is well-defined. Two possible predecessor sets at x
with the same earlier core labels have an ideal as their union,
still avoiding x and all its successors. Grow each to this union
topologically. Every new predecessor is outside W, so any change
would witness a forbidden edge with x. This also follows from
[the locality lemma](../../LinearMatroid/ChangeScan.lean).

An event at wᵢ for x means l(x) < i < r(x) and

    Δ(x,i) = dₓ(i−1) − dₓ(i) ≠ 0.

**At most two labels have an event at the same wᵢ.** Collect all
x with l(x) < i < r(x). They can form one contiguous string in
topological order immediately after wᵢ. Put all labels with r ≤ i
as late as possible before wᵢ, all with l ≥ i as early as possible
after the string. This respects P since both endpoints are
nondecreasing along its relations. Move wᵢ right across the string.
Every swap is legal and the change at x is Δ(x,i). Its negative
is the change at wᵢ by telescoping the two rank increments in each
matroid. The winning bit of wᵢ in each matroid can only decrease
as its predecessor set grows. It can drop at most once in each.
In particular the events, if two, have opposite signs.

**Tightness.** Take m independent triples (a,w,b). On each, M has
the parallel pair a,w and a loop b. N has the parallel pair w,b
and a loop a. Use empty P and W formed by the middle labels.
Even fixing the whole W order, both comparisons to each middle
label have independently realisable answers, read off from d at
the two leaves. There are 4^m outputs, requiring 2m comparisons
in the worst case.

## 2. Find the events without sorting W

The first implementation simply sorts W and enumerates the gaps
for each x. The following alternative uses repeated keys to avoid
the sorting term. An index in W is represented by the **name of
its owner**, with two public sentinels. The algorithm never needs
the numerical indices.

Use [batched set extrema](../../THEORY.md#verification-and-sampling)
on W for all l and r, costing expected O(m log₂(2+n/m)). Give each
label the level equal to the maximum number of C-to-C Hasse edges
on a path ending there, counting an empty path as zero. Levels
are nondecreasing in P. Two comparable C labels at the same level
must have a W label strictly between them.

For each level t from 0 to h−1 make an artificial order.

* Keep W in its actual order.
* Place outside labels of level below t early, immediately after
  their l owner. Place all other outside labels late, immediately
  before their r owner. Use fixed topological ties. At a shared
  core key the late labels precede the key and the early labels
  follow it.

These orders obey P by monotonicity of levels and endpoints. Solve
both matroids on all h artificial orders as one direct sum with
m+2 distinct keys and public occurrence ties. Use the
[combined passes bound](../repair/HYBRID_PASSES.md) with zero
forecast and total rank ≤ 2hn. This gives the second cost in the
theorem, including the extrema. The answers are ordinary basis
masks for each artificial order. At level zero save their difference
d⁰, the all-late answer.

Fix x at level t. For every feasible j take the prefix through
key j **including** its early labels (at 0 take the initial early
labels). It omits x and makes x available. Earlier-level outside
predecessors are already present. A same-level predecessor has an
intervening W label, so is present too. This proves that we can
read dₓ(j) by testing x against this prefix in both matroids.

For each matroid use its computed basis at t to obtain a threshold.

* If x is a winner set the threshold to r(x).
* Otherwise take the latest owner among the members of the
  fundamental support of x, including l(x) as an extra option.
  A loop thus uses l(x).

All such maxima need only one more expected O(m log₂(2+n/m))
batch on W. The threshold lies in [l(x),r(x)], because every
support member precedes x. The earlier basis members span each
prefix and are independent. Thus they span a losing x exactly
when they contain its entire support. A winning x cannot be
spanned before its turn. With thresholds a for M and b for N,

    dₓ(j) = [j < a] − [j < b].

If a = b there is nothing to ask. Otherwise each threshold strictly
inside (l,r) gives one event, of sign +1 at a and −1 at b.
**Equality tests on names suffice** to find all these events.
We know the bounds on each threshold already. Even the relative
order of a and b need not be learned.

## 3. Correct both sides

For each event ask whether x precedes its core label wᵢ. If yes,
add Δ(x,i) to d⁰ at x and subtract it at wᵢ. Return the result.

Indeed go from the all-late order to the truth by adjacent swaps
of inverted pairs. All such swaps respect P. There are no core-core
swaps. Swaps inside C have zero effect. Every outside label can
only move earlier relative to W. It crosses wᵢ exactly when it
precedes wᵢ in truth and i < r(x), necessarily with i > l(x).
The two changes are exactly those used by the algorithm. This
also explains why we do not have to solve either matroid on
the remaining labels.

## 4. Which edges can survive without a triangle?

In any change graph, **at most two edges in no triangle meet
any one vertex**. Consequently a triangle-free graph consists
only of paths, cycles and isolated vertices. Querying every edge
costs at most n comparisons and suffices by adjacent swaps.
Alternating two perfect matchings on an even cycle, one parallel
pair matroid per matching, gives an actual cycle at empty P.

To see the degree bound, fix w and walk between the smallest and
largest ideals making w available. These walks insert exactly
the labels incomparable to w. Track the change of the signed
marginal of w at each insertion. Every walk has at most two
nonzero steps by the same two-bit argument.

Consider a step y that is nonzero on some walk. Its value is
invariant under adjacent changes of walk unless y trades places
with some z. If this changes the step value, the mixed third
difference of the rank difference table at w,y,z is nonzero.
Indeed the step is a mixed second difference at w,y, and we are
taking its difference across z. The three labels are simultaneously
available at this prefix. Symmetry of the third difference means
each of the three pairs has a nonzero square before or after
inserting the third label. This gives a triangle. So a neighbour
in no triangle contributes on **every** walk. All its witnessing
contexts extend to walks, and all walks are joined by adjacent
swaps. This proves the bound, extending the
[one-matroid link argument](../exchanges/SWAP_LINK.md).

## Scope and checks

The cover is for the difference graph after any prior comparisons.
We have no universal cheap way to produce such a cover or a
sequence whose bills sum to O(n). The original linear-comparison
question remains open.

[Lean](../../LinearMatroid/ChangeCover.lean) checks the two-event
bound along a string from rank axioms, threshold clipping, event
detection, the net change from a late start and the third-difference
triangle identity. The construction of
the orders, repeated-key reduction and triangle argument are written
proofs. [Binary checks](../../scripts/check_change_cover.py) enumerate
legal orders, use minimum covers, reconstruct thresholds from
artificial bases, check the local degree bound and compare the
entire signed vector with greedy.
