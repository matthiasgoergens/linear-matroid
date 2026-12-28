# How many independent batches separate two orders?

[Stopping the paths early](../boundaries/WITNESS_ANCHORS.md) improves the
prediction criterion to expected F = O(n/log(2n)) without controlling
the entire diameter.

Take the transitive closure P of the comparisons so far. Put k(P) equal
to the largest k for which there are two disjoint chains of k labels
each, with **every** cross pair incomparable. A total order has k = 0.
An antichain on at least two labels has k = 1. A single long chain
plus any number of isolated points also has k ≤ 1.

Represent a linear extension by distinct numerical positions, cheapest
first. In one batch we may decrease positions, provided that choosing
the new position for *any subset* of labels and the old one for the rest
still gives distinct positions and a linear extension. Positions may
be renumbered between batches without changing order. Count a batch
or its reverse as one edge between orders.

**Theorem.** The diameter of this graph of extensions lies between
k and 2k. More precisely, any two extensions can each advance to the
same extension in at most k batches. The intermediate orders are for
the proof. An algorithm predicting the greedy basis may start from
*any* extension, without knowing the input's true order.

## Interleave the two lists

Run two cursors through the extensions on a shared clock. Write I,J
for the prefixes consumed. Keep both I ∖ J and J ∖ I of height at most
k, measuring height in labels. Consume identical next labels together.
If one list is finished, just finish the other.

Otherwise at least one next label can be consumed on its own. Suppose
both choices fail, with distinct next labels x,y. Then x is outside J
and y outside I, since otherwise the corresponding step only shrinks
differences. Both differences of the prospective prefixes I+x and J+y
now contain chains of length k+1. Adding y to J cannot remove anything
from I+x, and likewise for x. But prefixes are ideals, and the two
differences of any two ideals are mutually incomparable. Contradiction.

Let a and b be the resulting timestamps of each label in the two lists,
and c the pointwise minimum. All three respect P strictly. At any t,

    {x | c(x) ≤ t < a(x)} = J ∖ I,

and symmetrically for b. This controls the height of the labels still
waiting to arrive at each time, even when P itself has enormous height.

## A label can move more than once

Starting at f₀ = a, use integer slots and update simultaneously by

    fᵢ₊₁(y) = max({c(y)} ∪ {fᵢ(x) | x <ₚ y}).

The slots decrease weakly, by induction using monotonicity of the
update and f₁ ≤ a. Break all ties by the same fixed extension, on
both paths and in every mixture. For x <ₚ y even the old slot of x
is no later than the new slot of y, so every mixture is legal.

If c(y) ≤ t < fᵢ(y), there is a chain of i+1 labels ending at y in
the waiting set at t. For i = 0 use y alone. Otherwise a predecessor
had slot above t in the previous round. Its target is earlier than
y's, so apply induction and append y. Taking t = c(y) shows fₖ = c.
The identical argument from b finishes the proof of the upper bound.

[BatchDistance.lean](../../LinearMatroid/BatchDistance.lean) proves this
upper bound as `BatchDistance.distance`, including interleaving,
propagation, tie breaking and legality for every subset. It takes a
finite enumeration and two bounded injective rank functions. The
remaining results below are written proofs.

## Why k batches can be necessary

Take witnessing chains A and B. There is an extension putting all of
A before B, by listing the downward closure of A first. Likewise for
the reverse. Count pairs with a B label before an A label.

In an advance batch, at most one B label can overtake a fixed A label.
If two did, the later B's new position would have to precede the
earlier B's old position, forbidden by the mixture moving only the
later B. Thus the count increases by at most k. Interchanging A and B
bounds the decrease by k too, so this works for reverse edges as well.
The extreme orders differ by k² pairs.

## Consequences for arbitrary matroids

Use the [one-batch bound](../boundaries/ANCHOR_ROUNDS.md) F on new greedy winners
from any fractional cover of possible exchanges. Since all bases have
the same size, the same bound holds in reverse. Thus any compatible
greedy prediction misses at most **2kF** true winners. Likewise the
[one-batch union bound](../../LinearMatroid/AnchorUnion.lean) gives

    R(⋃ Aᵢ) ≤ 2k Σᵢ R(Aᵢ),      R(⋂ Aᵢ) ≤ 2k Σᵢ R(Aᵢ),

where R is the range of the winner count over compatible orders.
For intersections take complements. When k = 0 all ranges vanish.

Now use the [sparse anchors](../boundaries/ANCHOR_ROUNDS.md#hit-intervals-and-sort-just-the-anchors).
With L = ⌈log₂(2n)⌉, sort at most ⌈n/L⌉ labels hitting every open
P-interval of size at least 4L². Call the resulting order Q.

For two mutually incomparable chains in Q, at least one chain's
closed interval from first to last contains no anchor. Otherwise the
two anchors are comparable or equal, giving a cross comparison.
Every relation within that chain already held in P, as a new relation
would put an anchor in the interval. Its interior labels therefore
belong to an open P-interval missing the anchors. The chain has at
most 4L²+1 labels. Hence **k(Q) ≤ 4L²+1** with O(n) comparisons.

This improves the previous cubic logarithm to a square. In particular
expected F = o(n/log²(2n)) uniformly on every minor now suffices for
[linear expected optimisation](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors).
A cover for P remains valid on Q. Finding sufficiently cheap covers
in general remains open. Small k alone says nothing about the number
of winners that can change in one batch, as the antichain illustrates.

## A logarithm survives linear preparation

Give the algorithm m disjoint chains of b labels for free, with no
other initial comparisons. Restrict attention to the m! input orders
that permute whole chains as blocks. At any leaf with k(Q) < b,
every two blocks have some cross comparison in Q. Even one fixes
their relative order on these inputs. Such a leaf accounts for at
most one block permutation. Here Q includes only comparisons and
their consequences, without a promise of contiguous blocks.

Under a uniform block permutation, the probability of reaching such
a leaf within t comparisons is at most 2ᵗ/m!, also for randomised
algorithms by fixing the coins. For example, given an expected budget
Cn on every input, take b = ⌊log₂(m)/(16(C+1))⌋, n = mb, and
t = ⌈4(C+1)n⌉. For large m the ratio tends to zero by
m! ≥ (m/2)^(⌊m/2⌋), and the probability of exceeding t is at most
1/4. Thus on some input k(Q) remains Ω(log n) with constant
probability. The initial chains matter. Starting with no comparisons,
the algorithm could leave the order untouched and have k = 1.
Adding comparisons can create chains as well as destroy cross
incomparability, so k itself is not monotone under refinement.

This lower bound concerns the diameter of the remaining order space.
It charges no necessary matroid work. The same matroid might give
identical bases at both extremes. Can linear preparation always get
k down to O(log n), or can we charge only the batches that matter
to the matroid?
