# Comparing only the unmarked keys

[A sharp range obstruction](../packets/VIRTUAL_SORTING.md) forces Ω(m log R)
comparisons for even one conditional bit in a region of m labels
with winner-count range R. The full instance has Θ(mR) labels.

Start with a partial order P and any matroid (contract the prescribed
C first). Write U for the u unmarked labels and X for the marks.
Let h be the maximum number of marked greedy winners over extensions
of P, and R the maximum minus the minimum. Count only comparisons,
with fixed tie breaking. In particular we may enumerate extensions.

* **Contraction.** In O(u log₂(2+h)) deterministic comparisons inside
  U we can refine P to Q and find a single contraction suppressing
  every mark in every extension of Q. Its rank equals the maximum
  marked count over Q, hence is at most h. The [parallel pairs](SPAN_DELAY.md)
  with h = 1 and initial common price u take linear comparisons.
* **Membership.** In O(u log₂(2+R)) deterministic comparisons inside U
  we can construct two ordinary matroids on U. Optimising them in the
  actual U order gives the intersection and union of the U winners
  over **all** extensions of P with this internal order. They differ
  on at most R labels. The cost of those two optimisations is additional.
  For example [the general bound](../general/FLOOD.md) adds expected
  O(u H log₂²(2H)) for H = 1 + log* u when u is positive.

Neither overhead depends on the number of marks. The distinction
between h and R is necessary for the first guarantee. Even at R = 0,
[graphic shields can require sorting U](SHIELD_REDUCTION.md).
No bound on total running time is intended.

## Put the marks first whenever possible

For the proof, fix the actual order on U. For x in X let Aₓ be its
unmarked strict P-predecessors. Place x immediately after the last
member of Aₓ, or before everything if Aₓ is empty. Within each slot
use a fixed linear extension of P on marks. This is legal. Marked
precedence implies inclusion of the A sets, and every required
unmarked successor of x follows every member of Aₓ by transitivity.

For each unmarked label this order puts **every** possible predecessor
before it simultaneously, subject to the internal U order. Thus its
U winners are contained in those of every other interleaving by
diminishing returns. It attains the intersection, and maximises the
marked count conditional on the U order. Call this the early scan.
We will never have to learn all the slots.

## A recursion shared by both algorithms

Process the initial slot separately. A node consists of a contiguous
block D of U and all marks whose slots are in D. Work on these labels
after contracting **all** labels of preceding blocks, including their
marks. Use the original P restricted to the node. In particular,
ignore any extra comparisons within the node when measuring h or R.

If the stopping test below fails and |D| ≥ 2, split D into balanced
halves by deterministic linear selection. Record comparisons certifying
every left key cheaper than every right key (compare with the boundary
key if necessary). A mark goes right exactly when Aₓ meets the right
half. This uses no comparisons of marked keys, even for very many
marks. The resulting concatenation respects P because it simply cuts
the early scan between slots.

Here is the charging argument. **Any** two local extensions can be
concatenated in child order. Every precedence across the cut points
forward, and the second child's contracted prefix is independent of
the first child's choices. Thus the two child maxima sum to at most
the parent maximum, and the two minima sum to at least the parent
minimum. Both h and R are therefore superadditive over the split.
The same argument applies to separating the initial slot.

If splitting requires a positive integer budget b (local h or R),
depth d has at most min(2^d,b_root) split nodes, each of size at
most ceil(u/2^d) in U. The full levels cost O(u log(2+b_root)),
and the remaining geometric tail costs O(u). For u = 0 no comparison
is needed. The arithmetic also follows from [SplitCharge.lean](../../LinearMatroid/SplitCharge.lean)
using the smaller of the budget and the local unmarked size.

## A single contraction

Stop if the local maximum marked count is zero. Otherwise split
unless at a singleton. At a singleton simulate the early scan directly,
with its unmarked label first. Keep the marked winners there and in
the initial slot. Their union W is exactly the marked part of the
early basis, since a skipped node contributes none. In particular
r(W) equals the early marked count.

Why is W a [common shield](SPAN_DELAY.md)? For any mark x all
unmarked labels in earlier blocks are certified cheaper than x.
Indeed Aₓ meets its own block, and the cuts put every earlier key
before that member. Induct over the terminal blocks. Earlier marks
are spanned by W and earlier unmarked keys by induction. At a
singleton the early scan therefore spans each mark using W and
known unmarked predecessors, including the singleton key. The same
argument starts the induction in the initial slot without a key.

In a skipped block use a local extension putting just the local
P-predecessors of x before x. Every mark loses there, so all those
earlier local marks may be dropped from the span test. This leaves
only the contracted prefix and members of Aₓ, as required.

The early scan itself respects Q because the only new comparisons
were internal to U. Its marked count gives the matching lower bound
on the rank of any common shield. This proves exactness after refinement.

## Two endpoint matroids

Now stop whenever the local **range** is zero. No adjacent swap of
incomparable labels of different colours can change the greedy basis
there. Such a change would exchange the two labels and change the
count. Hence the unmarked labels are a union of [possible-exchange
components](../exchanges/SWAP_COMPONENTS.md). The rank construction there gives
an ordinary matroid on the local unmarked labels reproducing their
greedy decisions in every local extension, in particular the early
scan. This step need not produce a minor.

At a singleton of positive range use a coloop or a loop according
as the unmarked label wins or loses when scanned first in this node.
Take the direct sum across terminal blocks. This gives the lower
endpoint matroid.

Repeat on the dual with reversed P and reversed internal comparisons.
Marked count becomes |X| minus its former value, so R is unchanged.
The new intersection gives the unmarked labels always losing in the
primal. Dualise this output matroid on U back and use the forward
order to obtain the union. Both endpoints are attained, so the size
of their difference is at most R by constancy of total basis size.

One can now use [gap queries](GAP_QUERIES.md) on these two problems.
The unresolved step for general optimisation is how to choose and
prepare many such regions cheaply while also paying for the internal
solves. A constant range alone imposes no difficulty bound on them.
For instance with X empty the endpoint problem is the original matroid.

## Solving many shields together

There is a second algorithm. Find the last member of every nonempty
Aₓ by one [set maxima batch](../batches/SPARSE_MAXIMA.md). For m marks this
takes expected O(u log₂(2+m/u)) comparisons for u positive. Contract
the initial slot, retaining its marked winners for the answer. Use
the original unmarked key for each remaining label's slot, unmarked
first and then marks in the public order within a slot. This simulates
the early order with at most one real comparison per solver query.
The marked part of the computed basis, including the initial winners,
is a tight shield.

Here one subtlety is that a solver need not reveal the order between
slots. Fix its comparison transcript including the maxima queries and
its random choices. For every compatible U order the simulated early
scan returns exactly the same basis. Contract its marked winners.
In that early scan all marks now lose, so each is spanned by the
contraction and its preceding unmarked keys. Any actual interleaving
with this U order only adds unmarked predecessors at each mark.
Consequently the contraction works on every compatible extension.
An early scan still witnesses tightness.

In particular the expected linear-comparison conjecture on arbitrary
matroids is **equivalent** to expected linear shielding in the total
number of labels. The reduction above gives one direction since the
maxima cost is O(u+m). [Series pairs](SHIELD_REDUCTION.md) give the
other even with m = u, one predecessor per mark and zero count range.
This equivalence concerns comparison complexity alone.

For a batch on u distinct shared unmarked keys, let m count all
marks with multiplicity. Suppose we know the aggregate per-key
winner counts for the unmarked restrictions, with each initial slot
already contracted. Apply [repeated-key repair](../general/KEY_SEAL.md) to the
direct sum of the simulated problems, using these counts as forecasts.
If t noninitial marked winners occur in total in the early scans,
then at most t unmarked wins disappear. Indeed insertion can only
remove old winners, and total rank cannot fall. The sum of absolute
count errors is thus at most 2t, even with ties within slots. We get

    O(u log₂(2+m/u) + t L ceil(log₂(2L)))

expected comparisons, where L = ceil(H log₂²(2H)). This charges
the linear term once for the batch. The cost of getting the initial
forecasts is separate. If the forecasts have aggregate absolute
error e, replace 2t by 2t+e in the argument.
