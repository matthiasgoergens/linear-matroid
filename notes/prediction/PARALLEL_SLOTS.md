# Parallel threshold tests paid for by fresh rank gains

[A limitation](../lower-bounds/LATTICE_ROUNDS.md#a-limit-on-universal-rank-based-skipping) rules out a single fixed system of linear total rank for general prediction if every complete transcript must work.

The [span interpolation algorithm](SPAN_SLOTS.md) can use few rounds
with the same asymptotic expected comparison count. The sampling
argument applies more generally to queries with hidden outcomes.

## One threshold

Suppose we have D possible queries. Each has a fixed but unknown
outcome. A query's outcome tells us which public matroid to put that
label in. We have one pile per matroid, initially empty, and may
discard a label as soon as **some** allowed pile spans it. When done,
every label must be queried or discarded. Take K ≥ 1 bounding the sum
of ranks. We may start with piles already filled by contracting them
and charging only residual ranks.

For any integer g ≥ 2 and t ≥ 1 with D ≤ K g^t, we can finish in
t rounds with at most **2gK expected queries**, on every fixed input.
The algorithm always succeeds. The round bound is deterministic.
In particular logarithmic rounds suffice for linear work in K.

In successive rounds independently sample the still active labels
at rates

    1/g^(t−1), 1/g^(t−2), …, 1.

Query the whole sample simultaneously, add each answer to its
designated pile, then discard all newly covered labels. Independent
fresh coins matter. We may condition on the entire past.

**One-round inequality.** At sampling rate 1/(q+1), let H be the
sum of rank gains this round and L the number remaining afterwards.
Then

    E L ≤ q E H.

To see this, fix the true assignment of all active labels to piles,
unknown to the algorithm. Let F(S) be the sum of ranks after adding
just S according to that assignment. This is monotone and submodular
by restriction to each colour and addition. In a public enumeration
of the active labels, a surviving label must be unsampled and raise
the rank of its true pile even after the whole sample. In particular
it would raise rank after the earlier sampled labels. Conditional on
those earlier coins, the probability of skipping such a potential
increment is q times the probability of taking it. The taken increments
sum to exactly H. This proves the inequality. Discarding a label
using the wrong pile is harmless and can only help.

The first round costs D/g^(t−1) ≤ gK in expectation. Each further
round costs in expectation at most g times the preceding expected
gain, since its rate is g/(q+1). Gains telescope to at most K.
Charging the total rank anew in every round would lose a logarithm.

In fact any schedule of reciprocal integer rates ending at one, with
successive rates growing by at most g, costs at most the expected
first batch plus gK. The trigger for this argument is that **a live
query would still give a unit gain under its true outcome**. For
general optimisation we lack piles of total rank O(n) whose coverage
would suffice to determine the answer.

## Many cuts at once

Use the notation of [span slots](SPAN_SLOTS.md). For an interval
bounded by two nested cuts A ⊆ B, the candidates are B−A. The two
piles start at A in U and X−B in V. The hidden colour at threshold i
is the actual comparison to i. Discard by placing the label on any
side spanning it. The initial piles are sound at i by nesting of true
prefixes, and added comparisons are true. Discards add no rank and
preserve soundness. Thus one cut fits the preceding proof with the
local budget Δ(A,B).

At one node we may choose several internal thresholds and run all
these algorithms independently on the **same** interval. Their cuts
Cᵢ may cross. In increasing threshold order replace each by

    C'ᵢ = union of Cⱼ over the chosen j ≤ i.

Each earlier cut is spanned by the true early side at i, and enlarging
Cᵢ only shrinks the requirement on the late side. Thus all cuts remain
valid, nested, and between A and B. Recurse on the resulting gaps.

Let m be the number of sorted thresholds, D the outsider count, K the
sum of the two ranks, and B₀ ≥ 2 an integer branching factor. Use a
tree of height h with B₀^h ≥ m+1. For D ≤ K g^t, the total bounds are

    rounds ≤ ht
    expected comparisons ≤ 2g (B₀−1) h K.

Indeed, at any level the pending outsider sets are disjoint, so first
batches cost at most (B₀−1)D/g^(t−1) in expectation. The local rank
budgets sum to at most K by telescoping between nested endpoints.
Multiply by at most B₀−1 independent cuts per node for later batches.
This aggregate argument avoids assuming the size-to-rank ratio stays
bounded in every child. Zero total rank requires no comparisons.

## The minimum-anchor duel

Over a field take the [fixed pool](ANCHOR_BARRIER.md) of at most
m² outsiders, with m = 2k+1. We may use K = 2m. For m ≥ 2 this gives

* With sorted anchors, O(m log m) expected questions in O(log² m)
  rounds using binary splits and g=2.
* With **unsorted** anchors and any t ≥ 1, O(m^(2+1/t)) expected
  questions in t rounds. Run all m thresholds at once with
  g = max(2,ceil(m^(1/t))). Ask all anchor pairs in the first round.
  No threshold needs its position in the order until the union step,
  since all start with the empty and full cuts.

In particular two rounds give O(m^2.5) against the cubic one-round
lower bound even on binary inputs. These are upper bounds, with no
matching claim for two or more rounds. For arbitrary matroids the
general theorem applies with the actual pool size, which may have
only an exponential bound in m.

## Checks

[Lean](../../LinearMatroid/ParallelSlots.lean) proves cumulative
uncrossing, the one-round inequality for a monotone function with
diminishing returns and residual count bounded by the sum of remaining
marginals, and the telescoping arithmetic on scaled expectations.
The hidden-colour instantiation, conditioning and multiway recursion
are written proofs.

[Python](../../scripts/check_parallel_slots.py) checks the exact
expectations for 1,024 laws on two different partition matroids,
then runs sampled interpolation on 22,440 order instances. It checks
nesting and both span conditions, including cuts changed by uncrossing.
