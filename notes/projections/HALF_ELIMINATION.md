# Eliminate hidden pairs by reserving half of each label

[Colouring the releases](COLOUR_PAIRS.md) locates hidden partners via tight sets and sparse count repair.

[Two candidate partners per label](../prediction/PIVOT_CHAINS.md) give a deterministic one-round prediction when nearly all labels belong to hidden adjacent pivotal pairs.

[Distinct replacement nominees](NOMINEE_LAYERS.md) remove the
adjacency assumption for exact batches and allow repeated elimination
without growing the number of copies.

The [hidden switches](../adaptive-tests/SHIFT_PAIRS.md) suggest a
question. Suppose we know **which labels** are in adjacent pairs
whose swaps change the optimum. Do we need the pairing to solve
the rest of the matroid?

**No.** One solve on twice the number of remaining labels recovers
their exact membership. It compares only remaining labels. We can
then recover the pairing for free and compare each pair once.
The paired labels can occur anywhere, interleaved with arbitrary
other elements. No representation or order of the pairs is needed.

There is also an unconditional comparison bound for partial count
predictions on arbitrary matroids. The two-copy construction completes
the counts with simultaneously optimal prefix guarantees.

## The hidden-pair theorem

Fix any matroid on n labels in a strict cheap-first order P with
optimum G. Call two consecutive labels pivotal if interchanging
them changes G. Equivalently, after contracting the cheaper prefix
they are parallel nonloops. The first wins and the second loses.
Consequently pivotal pairs are disjoint. Any collection can be
flipped simultaneously since swaps leave the set before every
later pair unchanged.

Give the algorithm a set S. Write B for its complement, b = |B|,
and h for the number of labels in S not covered by pivotal pairs
wholly in S. Neither h nor any pairs are supplied. There is a
single ordinary matroid solve on **2b labels** with at most b
distinct keys giving counts c on all n labels such that

    Σ_{i in B} |c(i) − 2 [i in G]| ≤ h.                       (1)

Thus outside S at most h membership bits can be wrong even if
every count of one is rounded the wrong way. Fair tie coins give
at most h/2 expected errors there. Missing an entire pair from S
costs nothing in h, but increases b.

Moreover, for every cheap prefix P' in the original problem,

    0 ≤ 2r(P') − c(P') ≤ h + [P' splits a pivotal pair in S]. (2)

The counts are the sum of two basis masks. Starting with either
basis, [simultaneous prefix repair](../repair/PREFIX_REPAIR.md)
gives the exact answer in expected O(n(1+h)) further comparisons.
The algorithm does not need to detect the promise. With
H = 1 + log* n the [general solver](../general/FUTURE_TREES.md)
therefore gives expected cost

    O(n(1+h) + b H log₂(2H)).

This is linear for bounded h and b = O(n/(H log₂(2H))). The
exterior problem can itself contain an arbitrary matroid as a
direct summand. The reduction gives no automatic speedup for a
large unstructured exterior.

## One solve on the exterior

Make two parallel clones of each label in M, then take the matroid
union of two copies of this extension on the same clone ground.
An independent set is one colourable red and blue with each colour
independent in the parallel extension. See the [union construction](../adaptive-tests/UNION_PILOT.md).
The rank is twice the original rank, by taking both clones of
one basis. Hence each full solution colours into two bases.
Finding a colouring by exhaustive search costs no comparisons.

Use the following order in the union.

1. First put one clone of every label of S, in public order.
2. Next put both clones of each exterior label in true weight order,
   with public ties between its clones.
3. Last put the remaining clones of S, in public order.

Step 1 is free. Contract the whole first block and restrict to the
middle for the one recursive solve. Step 3 is free since the set
preceding it is known. Return the number of winning clones per
label. No comparison between S and B is made.

More generally reserve q(i) in {0,1,2} clones of each i in S in
the first block, putting the rest last. Use a fixed master order
within each public block and reserve initial segments of clones.

## Two facts about reservations

**Dominance.** Suppose there exist two witness bases U,W with
combined counts q on S. Then the scan selects exactly q on S.
For every exterior prefix A,

    c(A) ≥ |A ∩ U| + |A ∩ W|.

Indeed the reserved clones are independent and the first two
blocks together contain a union basis, by assigning clones to
the witness colours. At the end of A, greedy fills the rank of
the reserved clones together with both copies of A. The same
witness assignment restricted there gives the inequality. Thus
every original prefix also has at least the combined witness
count. This argument holds simultaneously for all witnesses.

**Stability.** Change one reservation by one unit, even between
infeasible prescriptions. Just one clone moves between front
and back. Moving it earlier can only remove other winners by
diminishing returns. At most one disappears since the total rank
is unchanged. The reverse move undoes this. Consequently the
exterior count vector changes by at most one in ℓ₁ and the count
on any subset of the original ground changes by at most one.

These facts give a general guarantee. For any two bases U,W, let
e be the sum over S of absolute differences between the prescribed
counts and their joint counts. For **every** prefix P',

    2r(P') − c(P') ≤ e + (r(P') − |U ∩ P'|) + (r(P') − |W ∩ P'|).

Use dominance at the witness counts and change e reservations.
Either output colour has deficit at most this bound. In particular
the cost after the exterior solve is at most

    O(n + min_{U,W} (n e + area(U) + area(W))),

where area sums the deficits over the true prefixes. The algorithm
never evaluates this minimum. When the prescription is feasible,
the completion actually minimises the **sum** of both areas over
all exact completions, even for any nonnegative weighting of prefixes.

## Proof for hidden pairs

Use G and the basis obtained by flipping all pivotal pairs inside
S as witnesses. Their prescription differs from the half reservation
on exactly h labels by one unit each. Their combined deficit on
a prefix is one if it splits a flipped pair and zero otherwise.
This proves (2).

At the exact witness prescription every exterior prefix can be
extended to an original prefix splitting no flipped pair. Simply
stop immediately after its last exterior label, or at the start
for the empty prefix. The witness count saturates twice the rank
there, so dominance must be equality. Subtract the identical
reserved counts on S. Successive differences now show that the
exterior counts are exactly twice the optimum bits. Stability
over the h moves proves (1).

## Recovering the pairing when h = 0

Contract the recovered exterior winners and delete exterior losers.
In the resulting matroid on S every transversal of the true pairs
is a basis by simultaneous flipping. In their true order each
prefix of complete pairs is tight, meaning twice its rank equals
its size. Indeed the restricted order still gives the minimum
basis with the exterior fixed, so greedy takes one per pair and
fills each prefix to rank.

Enumerate **all** tight sets structurally. None splits a pair.
Otherwise a transversal choosing one point from each touched pair
would contain more than half the set inside it, exceeding rank.
Conversely two different pairs are separated by a tight prefix.
Thus identical tight-set membership recovers exactly the two-element
classes, as in the [flat prefix case](../pivots/FLAT_PREFIX.md#how-closely-must-the-bases-agree).
Only one comparison per pair remains. Use this shortcut on the
promise, or verify the answer and fall back to prefix repair.

## Checks

[Lean](../../LinearMatroid/HalfElimination.lean) proves the one-clone
change bound on the exterior scan from diminishing returns and rank
increments, and the saturation, deficit and rounding arithmetic.
The union construction, pairing recovery and algorithmic composition
are written arguments. The [finite check](../../scripts/check_half_elimination.py)
enumerates 1,395 labelled rank-three binary matroids on six elements
in fixed order and all 64 masks per matroid. It checks (1) and (2)
in all 89,280 cases and the pairing in the 2,698 cases with h = 0.
