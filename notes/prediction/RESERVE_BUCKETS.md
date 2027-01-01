# Small probe batches give small optimisation problems

[Bucket dots](BUCKET_DOTS.md) subtract exchanges spanning a whole bucket from the repair cost and count the probes supplied by boundaries.

Let X,Y be disjoint bases of size d covering the matroid. We know
Y in ordered nonempty buckets Y₁,…,Yᵦ, including the maxima of
nonfinal buckets. A label's slot is one plus the number of these
maxima strictly cheaper than it. The last slot extends to infinity.
Break ties by public ID. No information on X is required.

A single unweighted local search finds an integer j and gives
**both** of the following options.

* Use j boundary probes with the two individual guarantees of
  [reserve splitting](RESERVE_SPLIT.md).
* Make at most 2(d−j) comparisons. Reduce prediction of the original
  optimum to one ordinary matroid problem per bucket. The answers
  together with forced decisions form a basis missing at most j
  winners. The problems use disjoint labels, at most 2d−j in total.
  The sum of their excess sizes above 2|Yᵢ| is at most j.

Thus the price of getting few comparisons that distinguish the two
candidates is a **better** prediction guarantee on the original
problem. With small j we never need to locate each outsider among b
buckets by binary search. Each has just one proposed slot to test.

There is also a structural characterisation. Write δ for the
[bucket gap](BUCKET_PROBES.md#what-the-boundaries-can-tell-us).
Let h be the fewest pairs we must remove to obtain an **aligned
minor** as defined below. Then

    j ≤ δ ≤ 2j,                h ≤ δ ≤ 2h.

For example with singleton buckets h measures the loss to a
[paired minor](../projections/MATCHED_CUT.md) respecting this specific
order of Y. The second factor of two is sharp.

## Reverse the tie choice

Let Pᵢ be the first i buckets of Y. For a set S and x outside S
write t(S,x) for the first i with x spanned by S ∪ Pᵢ. Split
X = J ∪ R and put j = |J|. As in the sorted case maximise

    Σ over i=0,…,b of [r(J ∪ Pᵢ)+r(R ∪ Pᵢ)],

but now favour **smaller** j on ties. Stop at any local optimum
under moves of one label. The same integer potential argument works
using |R| as the tie score. Since X is independent and Y spans,
the thresholds below are between 1 and b. Summing marginal ranks gives

    x in J   ⇒   t(R,x) < t(J−x,x),
    x in R   ⇒   t(J,x) ≤ t(R−x,x).

For x in J compare with the maximum of bucket i = t(R,x). This is
an internal boundary by strictness. A cheaper x wins after deleting
R, since it raises rank even over J−x and Pᵢ. A dearer x loses
after contracting R since it is spanned by R and Pᵢ. For an arbitrary
slot assignment let f count X winners with Y first on ties and g
count X losers with X first on ties. Both conclusions work in these
respective orders too, giving f+g ≥ j by local completion. Minimise
over assignments to get δ ≥ j.

Give each x in R the proposed slot i = t(J,x). Then

    x is free over (R−x) ∪ Pᵢ₋₁,    x is spanned by J ∪ Pᵢ.

To bound δ from above place R in these slots, J anywhere. In the
Y-first scan, moving J to the front can only increase the total
number of X winners since anchor wins can only disappear. Now every
member of R loses. So f ≤ j. In the X-first scan move J to the end,
which can only increase g. Every member of R wins, so g ≤ j.

## Predict without finding the actual slots

Set J aside. Compare each x in R with the available ends of its
proposed slot to classify it as early, inside or late. Let L be the
late labels and E the early ones.

* In the deletion of J all early labels win by the free test above.
* In the contraction of J all late labels lose by the span test.

Let B be the optimum after deleting J and L. It has size d since Y
remains. It contains E by persistence under deletion. It also contains
**every** winner of the contraction of J. Indeed none is deleted and
the predecessor set used to test it only shrinks. These d−j winners
all belong to the original optimum too. Thus the exchange error of B
is at most j, paying just once for the two kinds of exceptional order.

To find B, contract E. The remaining labels are already partitioned
by slot. Solve each slot after contracting all earlier slots and
deleting all later ones. Adjoin E. This is greedy by consecutive
ranges, irrespective of internal order.

For the size bound let Rᵢ be all outsiders assigned to slot i in R,
including those later found early or late. Just before a slot let P
be the union of preceding anchors and assigned outsiders, and set
Q = P ∪ Yᵢ ∪ Rᵢ. The free tests give r(Q) ≥ r(P)+|Rᵢ|, by adding
Rᵢ first. The span tests give r(Q ∪ J) ≤ r(P ∪ J)+|Yᵢ|. Thus the
drop in r(P ∪ J)−r(P) is at least |Rᵢ|−|Yᵢ| and always nonnegative.
The initial value is j. Sum the positive excesses.

## Aligned minors

Contract an independent set C of h labels and delete a disjoint
set D of h labels. Require the surviving parts of X and Y to be
bases of size d−h. Assign each surviving X label to a slot so that
at every bucket boundary the prefixes on the two sides have the
same closure in the minor. Minimise h. Empty buckets are allowed
after removals.

To see h ≤ δ, choose an assignment attaining δ. Within each slot
contract all preceding slots and restrict to this slot. Let a,b be
the ranks of its X and Y parts and r the whole slice rank. The slot
contributes r−b X wins and |X in slot|−a X losses. Summing shows

    d−δ = Σ (a+b−r).

In the slice choose bases of the two sides. Take r−b members of the
X basis extending the Y basis to full rank and r−a of the Y basis
extending the X basis. Contract both chosen groups. Together they
are independent since they lie in the first extension basis. The two
remainders are bases of rank a+b−r. Delete all other labels of the
slice. The [simultaneous slice argument](../structure/FLAT_PACKING.md#preprocessing-slices)
performs these operations in one minor. Each pair of local bases
spans its slice over the preceding slices, giving aligned prefixes.
The surviving rank is d−δ, as desired.

Conversely use the aligning assignment. Put C ∩ X in the first slot
and D ∩ X in the last. In the minor, Y first gives no X wins and X
first gives no X losses, by prefix alignment and independence.
In the full Y-first scan we may move C ∩ X to the front and D ∩ X
to the end for an upper bound on f. Releasing the contracted Y
labels into their actual positions can create at most |C ∩ Y| new
surviving X wins, by persistence and basis size. Inserting D ∩ Y
can only reduce these wins. D ∩ X loses at the end, so f ≤ h.
For g, C ∩ X is already first and D ∩ X can be put last in the
last slot's X group. Releasing C ∩ Y cannot hurt surviving X wins.
Adding D ∩ Y can remove at most |D ∩ Y| of them. D ∩ X costs at
most its own size (move it after all Y for an upper bound on g).
Hence g ≤ h and δ ≤ 2h.

**Sharp example.** Use binary columns written as bit masks,
X = (1,2,4,8) and Y = (14,8,5,12) in four singleton buckets.
Contract 12 and delete 4. The X order (2,8,1) aligns with (14,8,5).
The maximum sum of slice overlaps over all 256 assignments is two,
so δ = 2 and h = 1. The two occurrences of 8 are distinct labels.

An alternative prediction uses an optimal aligned minor, found by
free search. Solve it with the zero-error rule above using its given
slots. Indeed aligned prefixes give the same span and free tests
with J empty. Add C back. Forcing C can cost at most |C−G| exchanges
and deleting D can cost at most |D ∩ G| more by persistence of
surviving winners after deletion. This gives at most 2h exchanges
with no excess bucket sizes.

## Scope and checks

The actual work of solving the local problems remains. The order
of the buckets also costs comparisons if not already supplied. A
large j gives individual local votes, which can disagree with global
membership. These results alone do not give a general linear solver.

[Lean](../../LinearMatroid/ReserveBuckets.lean) proves the early and
late rank implications, the exchange error bound from safety of the
deletions, the rank charge per bucket and the final slice and bound
arithmetic. The transfer search, order constructions and simultaneous
minor argument are written proofs.

[Finite checks](../../scripts/check_reserve_buckets.py) cover 1,042
local splits and 125,040 combinations with true orders on the binary
and uniform rank-three tables. They search the minimum aligned loss
and gap independently and check the rank-four example exhaustively.
