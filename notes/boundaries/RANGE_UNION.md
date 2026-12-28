# Crossing cuts can cost a factor of the comparison height

[Sorting sparse anchors](ANCHOR_ROUNDS.md#simultaneous-control-of-all-unions-and-intersections)
replaces the height factor below by O(log³(2n)) for the refined
transcript with a single linear budget of extra comparisons.

Write R(A) for the [range of the winner count](CHAIN_RANGE.md)
in A over all linear extensions of the current comparison order.
Let h be the maximum number of labels on a chain. Then

    R(A ∪ B) ≤ 2h (R(A) + R(B)),
    R(A ∩ B) ≤ 2h (R(A) + R(B)).

The dependence on h is necessary even in a connected graphic matroid
with no proper nonempty cut of range zero. Two cuts of range one can
have union and intersection both of range h/2.

Thus a constant number of overlapping cuts of bounded range can be
combined at bounded height. For example, if after linear preparation
each region in a binary merge tree is an intersection of at most k
such cuts or their complements, the deterministic merge theorem
finishes in linear comparisons for fixed k and height. The same holds
with the local block condition below for each intersection. No
general construction of that preparation is known.

## Route every extension to the same order

Let T = A ∪ B, a = R(A), b = R(B). Partition the labels into h
antichain levels by longest chain ending at a label. Within each
level use three successive blocks

1. A,
2. B outside A,
3. everything outside T.

Empty blocks are fine. Fix a legal tie order. Starting at any linear
extension, place the blocks one by one immediately after the already
placed prefix, using the fixed order within each placed block. Keep
the remaining suffix in its original relative order. These orders
are legal since the block index is nondecreasing along every known
precedence.

A label outside the block just placed can only lose membership.
Its cheaper set stays the same or grows, so diminishing returns
applies. The newly placed block itself can gain and lose labels.

* In the first step only A can gain. The count in T cannot decrease,
  since the total is fixed and its complement cannot gain. The
  increase in T is at most the increase in A, at most a, since
  T outside A cannot gain either.
* In the second step the same argument with B gives at most b.
* In the third step T can only lose. Every loss is counted at least
  once by A and B, neither of which can gain, so at most a+b are lost.

The final count differs from the starting count by at most h(a+b)
in either direction. All starts reach the same end. This proves the
union inequality. Complementation preserves range because all greedy
answers have the same size, giving the intersection inequality.

**Local version.** We only need a nondecreasing block index in h
triples with each first block contained in A, each second in B and
each third disjoint from T. Comparable labels can share a block.
For a given assignment of each label to one of the three types, use
one plus the largest number of strict drops in type along any chain
as h. Assign each label to the earliest triple allowed by its
predecessors. A strict drop costs one new triple, and no other step
costs anything. This can help even if the transcript contains long
chains.

**Many cuts.** The same proof gives R(⋃ Aᵢ) ≤ 2h Σ R(Aᵢ) in one
pass. Within each level assign each covered label to its first
covering set, then place the uncovered labels last. This avoids
multiplying the height factors. Complementing gives the corresponding
bound for arbitrarily many intersections.

## A cycle with doubled edges

Start with a path of 2m edges. Double each path edge, naming its
copies pᵢ and qᵢ for 1 ≤ i ≤ 2m. Close the path with a single edge z.
The only comparisons are two chains, cheap first,

    p₁ < p₂ < … < p₂ₘ,       q₂ₘ < … < q₂ < q₁.

Take A to contain both copies at odd indices. Take B to contain
the odd p's and the even q's. Neither contains z.

Ignoring z, the earlier copies consist of a prefix p₁ through pₖ
and the suffix qₖ₊₁ through q₂ₘ. Indeed pᵢ beating qᵢ implies the
same at every smaller index. The last of these earlier copies in
weight order is pₖ or qₖ₊₁, omitting unavailable endpoints.
Greedy takes all earlier copies unless z beats that last one, in
which case it substitutes z for that one edge. The two copies of
each path edge are parallel and the simplified graph is a cycle.

* A gets m or m−1.
* B gets m when k is even. Neither candidate for removal belongs
  to B. When k is odd it has m+1 before the possible removal,
  and both candidates belong to B.
* With z last, placing the entire p chain first or the entire q
  chain first gives counts m and 0 in the intersection. The union
  has counts m and 2m respectively. It cannot fall below m, since
  before removal it has m plus the number of even indices above k,
  and for k = 2m the only removable edge is outside the union.

Both ranges of one are attained. In fact z can trade with **every**
copy. For index i put the earlier p's of smaller index and the q's
of larger index first. Now pᵢ, qᵢ and z are all available, and any
one of them completes the tree. This proves connectivity of the
possible-exchange graph and rules out a proper nonempty zero cut.

Consequently even a submodular upper bound f on R must overcharge
at least one of A and B by a factor m, since f(A)+f(B) ≥ 2m.
This obstructs constant-factor approximation of all cuts at once.
The example itself is easy to optimise, even by merging the two
known chains and inserting z.

## Checks

[RangeUnion.lean](../../LinearMatroid/RangeUnion.lean) proves legality of
the intermediate orders, the winner monotonicity outside a block,
total rank invariance and both the block and height versions of
the two-set union inequality. The height theorem takes a supplied
strictly increasing level assignment. Complementation, the many-set
extension and the lower bound are written proofs.
[scripts/check_range_union.py](../../scripts/check_range_union.py) runs forest greedy on
every permitted order through m = 4 and checks all four ranges and
the substitutions with z.
