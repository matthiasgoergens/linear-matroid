# Discovering independent selections without sorting either basis

[Selection after two-row rejections](CLASS_SELECTION.md) permits
changing parallel classes subject to a common rank cap.

[Active comparison spans](../batches/ACTIVE_SPAN.md#finest-prefix-split-over-any-field)
now give expected linear discovery of the finest split for represented
matroids, even with nonuniform blocks.

Consider the [two-basis problem](PARTIAL_STEP.md). The ground set
is the disjoint union of bases B and C of size q. Minimise in a
strict order. For a prefix I of B in increasing weight order put

    N(I) = (M / I) restricted to C.

This is the same scan as in [batch insertion](../boundaries/CIRCUIT_BIRTH.md).
Here we only want the final optimum. We will never actually sort B.

**Selection theorem.** Suppose that for some fixed partition of C,
every N(I) is a direct sum of uniform matroids on those blocks.
The quotas can change at every step. We need neither the partition,
the quotas nor any prefix as input. Expected O(q) comparisons suffice.
There is no bound on the sizes or number of blocks. On all other
orders the algorithm either returns a certified optimum or reports
failure, within the same expected comparison budget.

For example, suppose the old columns in increasing order over the
binary field are

    e₁+e₂,   e₁+e₂+e₃+e₄,   e₁+e₃+e₄,   e₂+e₃

and the incoming labels are the four coordinate vectors. At each
step the old prefix spans exactly the same space as the corresponding
prefix of e₁+e₂, e₃+e₄, e₁, e₃. Thus the incoming pairs {1,2} and
{3,4} have quota sequences (2,1,1,0,0) and (2,2,1,1,0). Take the
two cheapest of the first pair and old labels 1,3 combined, and
likewise for the second pair and old labels 2,4. The first four-label
group actually has rank three in M. Its reduction to selection relies
on the order of B, and works for every interleaving and order of C.

## Detecting a proposed split

Fix *any* partition C₁,…,Cₘ of C into nonempty blocks. Write
sⱼ = |Cⱼ| and Fⱼ = C − Cⱼ. Project the old labels individually
against these blocks. Define

    Rⱼ(X) = r(Fⱼ ∪ X) − |Fⱼ|,       X ⊆ B,
    Wⱼ = minimum basis of Rⱼ.

A **feasible assignment** is a partition of B into Bⱼ with each
Fⱼ ∪ Bⱼ a basis. One always exists, and can be found by unweighted
search. The following conditions are equivalent.

1. Every N(I) splits across the proposed partition. The summands
   need not be uniform here.
2. The Wⱼ are disjoint.
3. Any feasible assignment has Bⱼ = Wⱼ for all j.
4. One feasible assignment passes the following comparison test.

For each y in B, in every block j other than its own, find the
members of Bⱼ exchangeable for y at Fⱼ ∪ Bⱼ. Take the union of
these sets over j. Mark y **bad** if some member is dearer than y.
Pass if no label is bad. This is one [shared maximum per old
label](../../THEORY.md#verification-and-sampling), costing expected O(q)
comparisons. Structural work can be exponential.

**Proof.** For every X ⊆ B, Rⱼ(X) is the rank of Cⱼ in the dual
of N(X), by the dual rank formula and independence of X. The sum
of these ranks is at least |X|, the full dual rank. Equality holds
exactly when the dual, equivalently N(X), splits over the blocks.
Indeed when the ranks add, a basis of each part together spans and
has the right size, and independent subsets can be extended inside
each part.

For completeness, the inequalities ∑ Rⱼ(X) ≥ |X| allow us to assign
all old elements to independent sets. Induct on ground size. For
a nonempty proper tight set X, assign inside X first. Every part
fills its rank there. Contract X in each rank function and assign
the rest by induction, using the inequality on X ∪ Y minus the
equality on X. If there is no such X, assign one element to a
part where it is a nonloop. Contract it in that part and delete it
elsewhere. Every nonempty remaining subset had at least one spare
unit and loses at most one. The empty case is immediate. At the
top, total available rank is q so every part is filled.

For every true B prefix I, |Wⱼ ∩ I| = Rⱼ(I). Thus disjointness
implies equality of the sum at each prefix. Conversely at equality
the inequalities |Bⱼ ∩ I| ≤ Rⱼ(I) must all be tight for any feasible
assignment. Taking differences along prefixes proves Bⱼ = Wⱼ.
Finally the comparison test checks exactly the fundamental circuits
for optimality of each Bⱼ in Rⱼ.

## One bad label pays once

For each j solve on Aⱼ = Bⱼ ∪ Cⱼ after contracting Fⱼ and deleting
the other old labels. Let L be the union of these rank-sⱼ answers.
Write G for the global optimum and H for the set of bad labels.

    |L − G| ≤ |H|.

This holds even if L is dependent in M. Indeed every x in L − H
wins globally after deleting H. In its local rank test take the
contracted labels and all cheaper local labels. This set spans
every cheaper label outside H. Other incoming labels are contracted.
Other good old labels have their fundamental supports inside the
set by the comparison test. Hence x raises rank over the cheaper
surviving labels. The spanning proof is in M and can use local
labels in H, even though the conclusion concerns the deletion.

Also G − H survives deletion. Thus (G ∪ L) − H fits inside one
basis of rank q, proving the bound. At H empty this proves exact
composition. A bad label can fail tests in many blocks and still
cost just one miss.

There is a comparison-cheap version even when the local matroids
are hard. Take the sⱼ cheapest labels Pⱼ in each Aⱼ by ordinary
selection, and put P = ⋃ Pⱼ. Greedy in that block takes exactly
r(Fⱼ ∪ Pⱼ) − |Fⱼ| of them. Therefore

    |P − G| ≤ |H| + ∑ⱼ [q − r(Fⱼ ∪ Pⱼ)].

Both charges can be computed. This is the score returned by
[the prototype](../../scripts/prefix_blocks.py), with no need to solve any
ordinary minor. A score of zero certifies the answer. A small
score bounds the cost of [repair](../repair/SQUARE_REPAIR.md) with symmetric
difference at most twice the score.

## Finding the uniform blocks

Under the selection theorem's promise, let hⱼ(I) be the rank of
block Cⱼ in N(I). All labels in the block become loops simultaneously
when hⱼ reaches zero. Each old step lowers total rank by exactly
one and no block can increase, so no two blocks vanish together.

A label c becomes a loop precisely when I contains its entire
fundamental support in B. Thus group incoming labels by the
**most expensive old member of their supports**, obtained by one
shared batch of maxima. This recovers exactly the promised partition.

Now take any feasible assignment and run the test and selections.
There are no bad labels. In block j we have

    |I ∩ Bⱼ| = Rⱼ(I) = sⱼ − hⱼ(I).

For any X ⊆ Cⱼ, I ∩ Bⱼ spans I over Fⱼ. The projected local rank
of (I ∩ Bⱼ) ∪ X is therefore

    |I ∩ Bⱼ| + min(|X|, hⱼ(I)) = min(sⱼ, |I ∩ Bⱼ| + |X|).

Apply this at the global cutoff for the sⱼ-th cheapest label in
Aⱼ, using the old and incoming parts of the prefix. The selection
fills its local rank. Hence the score is zero. Only the two batches
of maxima and disjoint selections require weight comparisons.
In particular this includes a single arbitrarily large uniform block,
where preparing the answers to all insertions would force sorting.

## The finest general split by collisions

The finest partition across which every N(I) splits exists. Take
the equivalence relation generated by membership in a common
component at any prefix. One can discover it by at most 2q−1
**adaptive set-minimum queries** for q positive.

For a current block T write W(T) for the old optimum after contracting
C − T. Keep disjoint sets of claimed old winners D(T) ⊆ W(T).
Start with singleton blocks and empty claims. While some block has
fewer claims than its size, ask for the cheapest old label augmenting
D(T) over C − T. It exists since the projected rank is |T|. It
belongs to W(T), since contracting a subset of the optimum preserves
the other winners and greedy takes the first nonloop.

If unclaimed, assign the label to T. If claimed by another block,
merge the two blocks and unite their claims. Releasing contractions
preserves all old winners, so the invariant persists. A collision
cannot cross a valid split, since the two winners would persist in
two disjoint projected bases. At termination the claims exhaust B,
so the split passes the criterion. Each query either adds a distinct
claim or reduces the number of blocks.

The number of sequential minima is **not a linear comparison bound**.
For instance continuing to fill one giant block one label at a time
can learn an entire order. The uniform shortcut avoids this. Finding
a general cheap way of exposing useful splits or obtaining a small
score remains open. Even the finest split can consist of one block
whose projected matroids are far from uniform.

## Verification

[PrefixBlocks.lean](../../LinearMatroid/PrefixBlocks.lean) proves the local
winner lift after deleting the bad labels, the global error charge,
the selection deficit identity, prefix saturation arithmetic, the
mixed rank identity under the projected rank assumptions and the
distinct vanishing step calculation. The assignment construction,
dual interpretation, block discovery and algorithm assembly are
written arguments. Run `python3 -B scripts/check_prefix_blocks.py` for
small exhaustive binary examples, interleaved blocks, uniform and
Vámos tests, and comparison with direct greedy. The test extrema
use scans, so the tests check correctness rather than complexity.

[Intersecting cut reports](POOL_CUTS.md) tests linear menus of proposed cuts on arbitrary matroids and composes their answers even with overlaps.
