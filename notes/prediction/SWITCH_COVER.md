# One error budget across a whole tree of changing bases

In a recursive [improving cut](../exchanges/IMPROVING_CUTS.md) algorithm, one
troublesome label can spoil a comparison at every level. How often
must we pay for it? Here is a way to charge **one mistake for a
whole run**, however many splits it visits. The reference basis can
change arbitrarily, independently in every branch.

This extends the idea of [witness runs](WITNESS_RUNS.md) to
branching decompositions. The main difference is that even the
uncovered labels can stay undecided on both sides of a split.

## The prediction

Start with an arbitrary matroid on n labels and a strict cheap-first
order. At an internal node choose any basis B of the current minor
and partition its labels into children. For each child A contract
B − A and restrict to A. Solve the leaves exactly and return the
union P of the answers. P always has the correct cardinality, but
can be dependent. Let G be the original minimum basis.

At that node draw an edge b,x for every feasible exchange B−b+x
with x cheaper than b in different children. Only these edges count.
Call B's membership bit at a label its sign.

* On each label path make a vertex per maximal constant-sign run
  through internal nodes. Route each drawn edge to its two current
  runs. This is a bipartite graph, since the signs differ.
* **The number of misses |P − G| is at most the maximum matching
  size of this single graph.** In particular we may cover all
  repeated violations at a label of fixed sign for cost one,
  without identifying the cover or the matching.

More generally, mark any disjoint periods of consecutive internal
nodes on each label's path. Every drawn edge must touch a marked
label there. Each period with j sign changes costs

    1 + ceil(j/2),     or 1 + floor(j/2) if it finishes at a singleton.

The second rule means that its last node sends this label to a
singleton child. The sum of prices bounds misses. A period may
cross levels with no violations whatsoever. One can minimise over
all schedules after the fact. Constant-sign periods give the graph
claim by bipartite matching duality.

This is an unconditional error bound. To obtain general expected
linear comparisons it suffices to construct such trees on every
minor in expected O(n) comparisons, including leaf solves, with
expected price at most n/96 by [prediction and repair](../repair/PREDICT.md).
A comparison established earlier need never be reproved. One may
also cover every crossing edge whose desired orientation is still
unknown or false. The search for a cheap tree remains open.

## Proof by changing constraints

Pad leaves by unchanged problems and work on the direct sum of
current problems at each depth. For analysis only, force the
marked labels to their current signs, meaning contraction for a
one and deletion for a zero, lifting contracted labels back into
the answer. This is feasible since the references themselves fit.

**Through a split the forced answer is unchanged.** In the induced
exchange graph after forcing, no improving edge crosses. Thus the
individual projected optima assemble to the optimum by the
[one-direction lifting argument](../exchanges/IMPROVING_CUTS.md#one-direction-is-enough-to-certify-a-block).
Projecting then forcing gives the same minors since the prescriptions
agree with the reference. This applies to each summand independently.

**Between splits only changes of prescriptions cost anything.**
On the new direct sum, pass from the old constraints to the new
ones in this order.

1. Release labels whose periods end, one at a time.
2. Simultaneously flip the continuing prescriptions whose signs change.
3. Impose labels whose periods start, one at a time.

Use the same rule for initial entry and final release. Treat adjacent
distinct periods as ending and starting. Every intermediate set of
constraints is feasible by either the old or the new prescription.
At an individual entry or exit, a change of the optimum is a single
exchange involving the prescribed label, by the fundamental circuit
or cocircuit rule. Exit into a singleton changes nothing.

At a simultaneous flip of j labels the prescribed bits change j
times in total. **At most j other bits change.** To see this,
remove the common constraints and let C,D be the old and new sets
of contracted labels among the changing ones. The free ground A
is identical in both tests. Compare both free answers to greedy on
A after contracting C ∪ D, even if dependent. Every winner of the
latter survives both tests by diminishing returns. The old test
has at most |D − C| extra winners, since

    r(A ∪ C) − r(C) − r(A ∪ C ∪ D) + r(C ∪ D) ≤ |D − C|.

The new test has at most |C − D| extra winners. No feasible
one-at-a-time route for the flips is needed.

**Cancel changes on the same label.** A period with j flips has
m changes of its own prescribed bit counting entry and exit, so
m ≤ j+2, or m ≤ j+1 with singleton exit. Over the whole proof
there are at most Σ m other bit changes by the previous bounds.
The m changes on its own label contribute only m mod 2 to the
final Hamming distance, by parity. Other changes to that label
outside this period are accounted for separately. Consequently

    2 |P − G| ≤ Σ (m + m mod 2).

Rounding each summand after division by two proves both prices.

## Special cases

**Changing the reference after every batch.** Retire any set of
labels to singleton children and keep the remainder together. This
is ordinary contraction and deletion with the predicted signs.
The result is a basis. A fixed cover of labels costs at most
Σ (1+floor(j/2)) with j the number of reference changes on each
covered label through retirement. Thus even one sign change on
every covered label is free. Ignoring all changes is unsound.
The [binary regression](../../scripts/check_switch_cover.py) has four misses
despite a three-label cover. The sharp family in
[witness runs](WITNESS_RUNS.md#why-a-static-cover-alone-fails)
also applies by choosing fundamental witnesses.

**Unordered pivot proposals.** Prescribe disjoint batches of row
and outsider sets of equal size. On the current reference swap
the batch, requiring only feasibility. Retire its labels at the
new signs and use the remaining rows as the next reference.
Every label changes at most once. The graph edges at this split
are exactly the failed [stable batch tests](../exchanges/STABLE_PIVOTS.md).
A single ordinary vertex cover on the original labels therefore
bounds the total number of misses across all batches, with unit
price even for a label involved before and during its own swap.
One can finish with the remaining reference by retiring it in
one last batch. On an exact optimum tail instead, use its true
signs for that final retirement. The surviving rows and outsiders
have had no previous sign changes, so the same bound applies.

All split choices can depend on previous comparisons. If the
whole tree is supplied, one may check every drawn edge via
[guessed graph comparisons](../batches/BUCKET_GRAPH.md) in expected
O(n log₂(2+k/n)) comparisons where k counts distinct failed
ordered tests. Collapse repetitions and choose either direction
if both occur. The graph algorithm's error count is at most k.
The prediction bound itself needs no verification step.

## Checks

[SwitchCover.lean](../../LinearMatroid/SwitchCover.lean) proves the free
answer change bound using rank differences, the two parity prices
and their sum. The tree construction and the conversion to a
trace of constraint changes are written proofs.
[20,000 retirement tests](../../scripts/check_switch_cover.py) exercise both
covers, including 71 failures of the naive unit charge.
[5,000 branching tests](../../scripts/check_tree_cover.py) enumerate choices of
which endpoint covers each violation, optimising the periods on
each path. They include 165 dependent predictions and 2,597 trees
where the period bound improved on separate covers.
