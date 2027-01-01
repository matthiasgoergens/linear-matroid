# All prefix bases at bounded layout deficit

[Moving cuts through blocks](BUFFERED_LAYOUT.md) uses three-block forecasts and charges rank only for exchanges reaching past an intervening block.

[Covering losers](LOSER_COVER.md) finds a suitable layout without
weights when nearly every label belongs to a reciprocal pair.

[Reordering before the scan](GAP_MERGE.md) gives linear comparisons
for final optimisation even with n^(1−ε) exceptions to a fixed bound.

Fix any matroid, any public layout and any strict price order (public
tie breaks). Write Aᵢ for the first i labels and G for the minimum
basis. Define

    d = maxᵢ (r(Aᵢ) − |G ∩ Aᵢ|).

**Theorem.** The optimum bases of **all** prefix restrictions can be
reported as a log in expected O(13ᵈ n) weight comparisons. In particular
every fixed maximum deficit gives linear comparisons, without knowing
the bound. Given k we can instead stop at the very first arrival making
the depth exceed k in expected O(13ᵏ n), returning the exact log through
that arrival and a violating gap. This is offline with free unweighted
computation. The exponential constant comes from a loose recurrence.

This handles the long arc surrounding many shorter ones that defeated
[keeping recent replacements](RETIRE_CUT.md). Unlike the
[area bound](LAYOUT_SLACK.md), it needs a maximum deficit bound for
linearity. There is no claim that a suitable layout is always cheap
to find.

## A more general simulation problem

Number positions from zero. At step x a deterministic client either
takes a free step or asks for the maximum of a subset of positions
0 through x containing x. The set may depend on **every previous
reply**. If the answer b differs from x, draw the arc b → x. Its
crossed gaps are precisely b < g ≤ x. The depth is the largest number
of arcs crossing a common gap. The theorem above holds for this entire
model with depth d. Victims can even be used again.

For matroids take a free step to include a rank increase. Otherwise
ask for the maximum of the fundamental circuit of x against the current
basis, dropping that maximum. As in the [incremental proof](RETIRE_CUT.md#the-arcs-of-the-exact-scan),
this maintains each prefix optimum. The winners of prefix g that
eventually disappear are exactly the victims of arcs crossing g, so
the two definitions of d agree. This identity holds also if we stop
the stream early and use its then current optimum.

The only comparison primitive needed is [batched set maxima](../../THEORY.md#verification-and-sampling)
on at most m keys and at most m fixed requests in expected O(m)
comparisons. Each call uses fresh coins.

## Contract of a recursive call

Given the state just before i, an exclusive end N and a floor f ≤ i,
simulate steps i through N−1, omitting positions below f from all
maximum queries. Keep the client's full state and save the original
query sets. Only the **replies** use the floor. Count loads from zero
inside each call, ignoring all previous arcs. Stop immediately after
the first step giving some gap load greater than k, or at the end.
Return the log and whether overflow occurred, even on the final step.

The size charged is N−f, which includes old eligible positions.
At depth budget zero, speculate that every answer is x. The resulting
queries are fixed. Ask them all together, with floor f, and correct
and stop at the first differing answer. This is exactly the first arc.

## Step from k−1 to k

For positive k maintain a tentative log. Start with s = f. Between
epochs, raise s to the rightmost gap with tentative load k if larger.
Do not lower s. Write i for the next unprocessed position.

1. Let a = i−s. Run a child of budget k−1 starting at i, floor s,
   with nominal horizon w = a+1, truncated at N. If it finishes
   without overflow short of N, double w and **restart from i**
   with the same state and floor. Repeat until overflow or end.
2. Append the last child's steps to the tentative log, updating the
   parent's loads. Stop appending at the first parent overflow, even
   inside the child log. End the tentative scan on overflow or at N.
   Otherwise update s and start the next epoch.
3. After the tentative scan, request every logged maximum in one
   batch with the **original floor f**. At the first disagreement
   correct the reply, truncate there and report overflow. With no
   disagreement return the tentative result unchanged.

**Why the audit works.** Before the first disagreement the state,
queries and loads are exact. A changed maximum must be a position
below the epoch's s. Thus s > f and the gap s was already saturated
before that epoch. Its load cannot have decreased. The corrected
arc crosses s, giving a genuine overflow right now. An earlier
overflow would have stopped the tentative scan. This argument also
covers a disagreement at the tentative overflow step. Without a
disagreement every step is correct by induction. It is harmless to
simulate states that will later be discarded. The client should be
defined on any history of replies belonging to the queried sets,
which is automatic for the circuit update since each exchange is legal.

**Why the floor advances.** Every nonterminal epoch ended with a
child overflow. Therefore k arcs of **this epoch alone** cross some
gap g. All their right endpoints are at least i, so all k cross
max(g,i) as well. The parent has not overflowed. Its new floor
is consequently at least i. This is why the child forgets the old
loads. With inherited loads, some of the k arcs might end before i.

## Cost

For one epoch let g be the length returned by the last child before
any truncation by the parent. Each trial has size at most a+w ≤ 2w.
The sum over trials is less than four times the last nominal width.
That width is a+1 or less than 2g, since a preceding trial would have
finished without overflow. Hence child sizes total at most 4a+8g.

The old ranges [s,i) are disjoint across epochs by floor advancement.
The g-length ranges are also disjoint, since only the last epoch
can discard part of its final reply. Each family has total length
at most N−f. Hence **all trials together have size at most 12(N−f)**.
With one linear unit for the audit the per-key rate obeys

    C₀ = 1,    Cₖ ≤ 1 + 12 Cₖ₋₁ ≤ 13ᵏ.

Use the entire stream and floor zero at the root. Trying budgets
0,1,…,d costs a geometric sum. A failed run witnesses a lower bound
on the full depth since arc loads never decrease. One can interleave
sorting to cap the comparison bound at O(n log(2+n)).

## A limit specific to reporting the history

Take a direct sum of copies of the rank-k uniform matroid on 2k
labels, laid out one copy at a time. In each copy the last k labels
are all cheaper than the first k. The second half evicts the first
half in decreasing price order. The depth is k, and the logs reveal
an arbitrary permutation per copy. Under independent uniform
permutations, the comparison tree leaf entropy gives Ω(n log k)
expected comparisons for k ≥ 2, also for Las Vegas algorithms by
fixing their coins. The **final answer is constant on this family**.
This lower bound cannot be applied to final-only optimisation.

## Checks

[Lean](../../LinearMatroid/DepthScan.lean) proves the witness shift, audit
load increment, geometric trial bound, epoch summation and rate
inequality. The recursive simulation and its correctness argument
above are written proofs. The [Python test](../../scripts/check_depth_scan.py)
uses naive maxima in place of the comparison primitive, checks the
12-fold bound within each call and compares each stopping log with
greedy recomputed from scratch. It includes all labelled four-column
binary matrices with two rows in all price orders, random larger
examples and nested outer pairs around disjoint inner pairs.
