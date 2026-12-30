# One partition works for every interleaving of two orders

[Guessing levels](SCORE_LAYERS.md) allows even infeasible guesses and costs at most two membership errors per unit of total displacement.

Fix a basis B (rows), with outsiders X. Minimise with distinct prices.
Keep both internal orders, but temporarily put **all outsiders before
all rows**. Suppose we have found any family of [stable batches](STABLE_PIVOTS.md)
in this temporary order. We know only their endpoint sets. They may
overlap arbitrarily. Group labels by which batches contain them.
Call each nonempty group a cell.

**Theorem.** Construct a minor on each cell without further comparisons.
For every interleaving of the two internal orders, the union of the
minimum bases in these minors is the true minimum basis. Even if the
family is exponentially large, another expected O(n) comparisons suffice
to do all of the following on the actual interleaving.

* Identify exactly which proposed batches are still stable.
* Settle every cell where the rows alone or the outsiders alone form
  the local optimum.
* Leave only disjoint smaller optimisation problems on the remaining
  cells, with no interaction or repair cost. A single remaining cell
  could still be the whole input.

All claims count weight comparisons. We allow unlimited structural
work, including enumerating a family. Finding the family is a separate
cost. No pivot matching is supplied or recovered.

## Why a failed pivot is still useful

The [rank profile](RANK_PROFILE.md) pairs some rows and outsiders.
Its dots depend only on the two internal orders. Every dot improves
in the temporary order. For an actual interleaving let W consist of
the dots (x,b) with x cheaper than b. The actual optimum starts with
B and swaps precisely these dots.

A reciprocal pair can be eliminated by contracting its outsider and
deleting its row. Reciprocity uses only the internal orders. The
[profile pivot lemma](RANK_PROFILE.md#why-eliminating-the-pairs-works)
removes just that dot from the profile, **even if the row wins**.
The row can therefore be recorded as a winner while we contract the
outsider in the problem used to analyse the remaining labels.

The temporary batches are ideals in the dependency order on all dots.
An actual batch is exactly a temporary batch contained in W. Indeed
any actual sequence is legal temporarily, and a temporary sequence
using only improving dots works unchanged at real prices. W itself
is a temporary ideal by the complete actual sequence. This also
follows from containment of predecessor intervals.

## Construct the minors directly from membership

For a covered cell D let H be the intersection of all proposed
batches containing it. Let P contain the labels of H that occur
in at least one proposed batch missing D. Equivalently P is the
union of the intersections of H with all those batches. Both H and
P are temporary ideals by closure. Their difference is exactly D.

1. Contract the outsiders of P and delete its rows.
2. On the remaining ground set contract all rows outside D and
   delete all outsiders outside D.

For the uncovered cell just perform step 1 with P the union of the
proposed batches. If there is no such cell we can omit this step.

To verify the construction, take a legal temporary sequence for P,
then extend it through H. The first part leaves all remaining dots
unchanged. The second part still works in the restricted minor in
step 2. At every pivot the outside contractions and deletions just
induce the fundamental exchange graph on the retained vertices.
It exhausts D, since every covered dot has both endpoints in exactly
the same batches. Consequently the cell profile consists of exactly
its own dots. The uncovered minor retains all remaining dots as well
as any unmatched labels. Applying the rank profile formula separately
now proves the theorem for every shuffle. The minors need not arise
as pieces of a direct sum of the original matroid.

## Two checks per cell

In each minor test the rows and the outsiders as candidate optimal
bases. Discard infeasible candidates structurally. At a candidate
basis each excluded element asks whether it beats the maximum
exchangeable basis member. There are at most n such requests across
both tests and all cells, so [shared set extrema](../../THEORY.md#verification-and-sampling)
give the stated expected cost. Use fresh randomness after preparation.

In a covered cell the outsiders pass exactly when every dot improves.
The rows pass exactly when none improves. A proposed batch survives
exactly when all its cells pass the outsider test. Failed cells never
invalidate the local answers in other cells, including cells which
required their prior elimination. In particular the settled cells
need not themselves form an ideal.

If m labels remain, sorting separately gives total additional cost

    O(n + sum over remaining D of |D| log₂ |D|).

Alternatively use the [general solver](../general/FUTURE_TREES.md)
on the remaining minors. A sufficient preparation for universal
linearity is now to spend expected O(n) comparisons and leave at most
(1−δ)n labels in expectation for some fixed δ > 0 on every instance.
Recurse on each remaining minor with fresh coins. The expected total
size by generation is bounded by a geometric series, even allowing
occasional rounds of no progress. Bounded cells can also be solved
directly before measuring progress. No such general preparation is
known here.

## Two uses

**Unrelated menus.** Give any list of row sets A and any list of
outsider sets C. For each A find the minimum basis on X alone after
contracting B−A. For each C do the reversed dual construction with
reference X. Only internal comparisons are required. These answers
are exactly the temporary maps f(A) and g(C), since outsiders go
first in both respective problems. Keep mutual matches f(A)=C and
g(C)=A. These are precisely the temporary stable pairs in the menus.
The cell tests now answer **every** real stability question in the
Cartesian product for expected O(n) further comparisons. There is no
charge per occurrence of a label in the mutual matches. Learning the
internal answers can still be expensive.

**Extra batch capacity.** Let U(t) denote the union of all temporary
batches of size at most t in pivots. The actual union is exactly

    U(t) ∩ W

in dot notation. Indeed intersect any witnessing ideal with W. This
keeps the desired improving dot and can only reduce size. Thus if a
temporary ideal H lies between U(t) and U(t+s), its actual improving
part lies between the corresponding actual unions and is stable.
One local solve on H recovers this part. More finely, if H is the
union of proposed batches, only mixed cells inside H need solving.
This transfer works at arbitrary dependency height. It does not by
itself find the temporary ideal or bound the mixed mass. The
[graphic sorting example](../projections/STABLE_BARRIER.md) already
has W equal to all dots, so finding exact temporary coverage remains
hard even when the price checks are trivial.

[StableCells.lean](../../LinearMatroid/StableCells.lean) proves the
ideal clipping identity for any monotone size function, the two
ideals defining a cell, and the simultaneous test from cell answers.
The profile argument, construction of matroid minors and expected
comparison bounds above are written proofs.

[An exhaustive check](../../scripts/check_stable_cells.py) compares the
decomposition and the surviving family with direct greedy solves on
every binary representation [I₃ | A] with three outsider columns,
all subfamilies of nonempty temporary batches and all shuffles of the
fixed internal orders. There are 150,540 cases.
