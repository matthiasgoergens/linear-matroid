# Sampling twice to find all splitting columns

**Update.** [Storing a tree and searching it in batches](TABLE_ROUTE.md)
removes the iterated logarithm. This note records the earlier algorithm.

There are r rows of symbols in m columns. The columns have distinct
hidden priorities. Starting with one class, process the columns in
increasing priority order, splitting each class by the current symbol.
Which columns actually split a class?

**Theorem.** The unordered set of splitting columns can be found in

    O((r + m) (1 + log* r))

expected comparisons on every input. This is an exact algorithm for
arbitrary symbols. Take log* to stop at size at most one. Structural
work on the table is free. By the [two-row reduction](ROW_SPLIT.md)
this gives O(n (1 + log* n)) expected comparisons for the union of
all one- and two-row projections in **any matroid**.

The distinction between the union and the individual reports is
essential. Put a single 1 in each row and each column of a square
binary table and zeros elsewhere. The first difference of each pair
of rows is the cheaper of their indicator columns. Reporting all
these differences would sort the columns. The union just omits the
maximum.

For rows x,y write D(x,y) for their first differing column, with
columns ordered by priority. Remove duplicate rows throughout by
keeping one representative initially. Every pair of distinct rows
now has a difference. The desired output is the union of D(x,y).
We will explicitly learn these labels on a small row sample, then
learn just one more per remaining row.

## What one sample settles

Consider a group of distinct rows and some sample S of its rows.
Suppose all sample-pair answers are known and included in the output.
For now suppose S is nonempty. For each unsampled x choose an anchor
a in S maximising D(x,a), so x and a agree as long as possible.

**Choosing a uses no weight comparisons.** Run a tournament between
sample rows. To compare a and b look up c = D(a,b). If x agrees
with b at c choose b, otherwise choose a. If x differs from both
before c they tie. Otherwise the matching symbol wins and a third
symbol gives a tie. This works even though we do not yet know either
contestant's score.

Obtain all departure columns i(x) = D(x,a) with one
[set minima batch](../../THEORY.md#verification-and-sampling), querying
the disagreement sets of the chosen pairs. Report each of these
columns. Recurse only on the following children:

* Group unsampled rows with the same departure column i that
  **agree through i**, including the symbol at i.
* If the sample was empty, take the whole group as one child.

Here and below the batches are shared across all groups of the round.

### Why no answer is lost

If x is unsampled and y is sampled, k = D(x,y) is at most i(x).
For strict inequality the anchor of x also differs from y first at
k. So every pair touching the sample has been covered.

Now take two unsampled rows x,y with anchors a,b and suppose their
first difference k was not reported. If k is before both departures,
a and b already report it. If k lies strictly between the departures,
say i(x) < k < i(y), then D(x,b) = k contradicts maximality of a.
Equality with either departure would report k directly.

Thus both departures precede k. The rows agree through both of them,
so D(y,a) = i(x) and D(x,b) = i(y). Maximality in both directions
gives i(x) = i(y). These two rows are in the same child. Conversely
any pair inside a child still has the same first difference in the
original table. This proves exactness by induction.

### Forming children without sorting departure columns

First group by departure column i and symbol there. Within such a
bucket compare i with each **distinct** first difference among its
anchors, skipping equality. There are at most as many such columns
as anchors minus one, since each increases the number of classes
among those anchors. Across all buckets this costs at most r
comparisons, even if an anchor occurs in many buckets.

Partition the bucket by its anchor symbols on those first differences
that precede i. The anchors agree before i exactly when these vectors
agree. The rows themselves match their anchors before i, so this
gives precisely the required children. Merely grouping by departure
column and symbol could combine unrelated branches.

## One round costs expected O(r + m)

At the start of the round let k bound every current group size.
The groups are disjoint in rows and use the same m columns.
For k ≤ 64 finish all pairs in one batch of O(r) sets. Otherwise
put g = ⌈log₂ k⌉ and sample rows independently at rate 1/g².
Conditional on the current groups the expected sample size is
at most r/g². We have at most rk sample pairs, potentially too
many to query directly in the stated budget.

### A second sample on columns

For the fixed sampled pairs, sample columns independently at rate
1/g. Find the first sampled difference of every pair with a
nonempty sampled disagreement set by one shared minima batch.

Filter the full set of columns as follows. Keep all sampled answers.
Keep x if it separates any queried pair without a sampled answer.
Otherwise keep it if it precedes any sampled answer of a pair
it separates. This last test needs only the maximum of those
answers, found simultaneously for all x by a shared maxima batch
and a scan. Ignore columns separating no queried pair.

Every true first difference survives. To bound the retained count U,
observe that retention of x is independent of its own sample coin.
Indeed it is retained exactly if it separates a queried pair with
no strictly earlier sampled difference. The retained sampled columns
are precisely the distinct sampled answers. Their number is at most
the total number of sampled **rows**, by counting class increases
separately in each group. Therefore

    E U ≤ g E[number of sampled rows] ≤ r/g.

Finally compute the first differences for all sampled pairs on
the retained columns by another batch. This is a direct use of
[shared filtering](BATCH_REPAIR.md#one-filter-for-an-arbitrary-family-of-matroids)
where we can avoid sorting the survivors.

For clarity, the first and last minima batches each have at most
rk queries on a random number u of keys, with E u ≤ (r+m)/g.
The set maxima theorem costs O(u log₂(2+rk/u)) in expectation
conditional on the queries and the keys, with zero for u = 0.
Concavity and monotonicity bound its expectation by

    O(((r+m)/g) log₂(2+kg)) = O(r+m).

The filter, departures and child construction also cost expected
O(r+m) altogether.

### Keeping the next size bound deterministic

Set b = min(⌊k/2⌋, g⁴). Solve all children larger than b immediately
by one shared batch of pair minima. Carry just the other nonsingletons
to the next round with bound b.

For a fixed row x in a current group consider the classes containing
it after each prefix of the **true** order, including the empty prefix.
They form a chain fixed before this round's sample. Every child
containing x is a sample-free prefix class. In fact through x's
departure no sample agrees with it, by maximality. Every other row
in that class has exactly the same departure, since it agrees with
the same anchor before the departure and differs from it there.
The empty-sample case uses the empty prefix.

If the child has more than b rows, the smallest class in this fixed
chain having more than b rows must miss the sample. If no such
class exists the event is impossible. Thus the probability for x is
at most exp(−b/g²). Charging at most k partners per such row bounds
the expected number of extra queries by

    rk exp(−b/g²) = O(r),

since eventually b = g⁴ and k ≤ 2^g. This argument requires no
independence between children. The extra batch costs expected O(r+m).

Two iterations of the bound k ↦ min(⌊k/2⌋, ⌈log₂ k⌉⁴) give at most
log₂ k for sufficiently large k, since (log log k)⁴ = o(log k).
Below a fixed threshold the halving rule finishes in boundedly many
rounds. Summing the conditional bounds proves the theorem.

## Scope

[Lean](../../LinearMatroid/TableSample.lean) checks the tournament choice,
the bucket criterion, sample exclusion and the pair decomposition.
The sampling estimates and comparison accounting above are written
proofs. [The implementation](../../scripts/table_sample.py) takes batched extrema
oracles. [The audit](../../scripts/check_table_sample.py) uses direct scans and
varies the rates and cutoffs to exercise recursion on small tables.

This result concerns the projection union. The later tree algorithm reuses
sample answers across levels even when only a few columns have been reported.
