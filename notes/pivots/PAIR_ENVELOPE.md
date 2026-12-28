# The smallest paired extension

Write P(M) for the largest number of pairs in a [paired minor](../structure/RECIPROCAL_WIDTH.md).
A paired matroid has two ordered bases whose matching prefixes span
the same flat. For every matroid M on n labels,

    min { s : M is a minor of a paired matroid on 2s labels } = n − P(M).

In particular **arbitrary orders on paired matroids suffice for the
general comparison problem**, with at most a factor two in input size.
The construction uses only series and parallel extensions. It preserves
representability over any given field.

## Counting pairs in an order

Order the labels in blocks of one or two. Count a doubleton x,y if
over the earlier labels each raises rank by one and together they
raise rank by one. The maximum count is P(M).

A paired minor gives such blocks by putting all contractions before
its pairs and deletions after them. Conversely, split uncounted blocks
into singletons and run greedy, choosing the first label in each pair.
Contract the chosen singletons and delete the rejected ones. In the
result the pairs still qualify. Indeed each first member still raises
rank over earlier pairs and all contracted singletons by independence
of the chosen basis and spanning of earlier pairs by their first
members. The second member was parallel to the first over the earlier
prefix, so adding contractions preserves the two spanning implications.
Rejected earlier singletons were already spanned. This gives matching
prefix flats. This description also gives a subset dynamic programme
for P, trying the final singleton or qualifying final pair.

## Losing a label costs at most one pair

Delete a singleton from a witnessing order. For each subsequent prefix
compare the original rank to the rank without that label. Their gap
starts at most one and never increases by diminishing returns. At a
counted pair each member still individually raises rank. If the pair
fails to qualify it now raises rank by two, consuming a unit of gap.
Deleting a member of a counted pair instead leaves zero gap after its
partner, losing only that pair. By duality the same bound holds for
contraction since P is self-dual. Thus a minor on n labels of a paired
matroid with s pairs has P at least s − (2s−n), proving the lower bound.

## Expansion attaining the bound

Start with a maximum order of blocks. Leave counted pairs alone. For
each singleton that raises rank add a parallel mate. For each other
singleton add a series mate. Use each mate alongside its original.
There are n−P pairs. For a transparent rank check use this formula for
the expanded rank of a set Z.

* Count one for each series block meeting Z.
* Add the old rank of the original labels present, interpreting a
  parallel block by OR and a series block by AND. Old paired labels
  retain their individual membership.

This is the parallel extension rank formula and its dual, applied to
disjoint labels. It includes a series extension of a loop. Thus on a
prefix of whole blocks only the number of series blocks is added to
the original rank. Within a new parallel pair either member supplies
the old rank jump. Within a new series pair either supplies the new
unit and the old label supplies no further jump. Original pairs keep
their jumps. The expanded matroid is paired.

Place series mates first, real labels in actual order next, parallel
mates last. The early labels are independent and the late ones cannot
win. Contraction of the early mates and deletion of the late mates
recovers M. Every comparison involving a mate is free. Taking only
singleton blocks works too and gives the simple 2n bound. In that
version every within-pair comparison is known in advance, and all
parallel blocks can precede all series blocks in the structural order
by starting with a basis. A partial solver could spend its entire
progress on mates, so this reduction asks for the final answer.

[PairEnvelope.lean](../../LinearMatroid/PairEnvelope.lean) checks the
rank-gap and lower-bound arguments. The block characterisation, duality
and expansion are written proofs. [scripts/check_pair_envelope.py](../../scripts/check_pair_envelope.py)
computes P independently by block search on all 512 binary [I₃|A]
examples, checks every one-label minor, constructs the extensions and
checks recovery on 20 orders per example.
