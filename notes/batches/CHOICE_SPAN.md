# Choosing a comparison direction separately for every target

**Update.** [Keeping several options on return](CHOICE_RETURN.md)
matches the one-sided bound for the best direction per target.

A label can be tested by looking at what is cheaper, or by looking
at what is dearer in the dual. Which search is short can depend on
the hidden weights. Running both to completion charges their sum.
We can pay close to their **pointwise minimum** and still answer
every query exactly.

The trick is to commit to a search on a thin sample. We can be badly
wrong about its cost on the full input. We therefore keep its answer
on the sample and correct all selected searches in one graph.

## A comparison theorem

There are m labels counting keys and targets separately, in a strict
order with public tie breaking. Roles may overlap. Give each target
a constant number of options. Each specifies

* the qualifying keys, either all keys cheaper than the target or
  all dearer, optionally restricted to a public subset,
* an arbitrary closure operator on keys.

A solution for an option is a subset of its qualifying keys with
the same closure as the whole qualifying set. Return **one** solved
option per target. Only comparisons cost anything.

Scan qualifying keys from the extreme towards the target, starting
at the cheapest for cheaper queries. Call a subsequence legal if
each key escapes the closure of the preceding members. Define

    kₓ = min over options at x of the longest legal subsequence length,
    W = Σₓ (1+kₓ) log₂²(2+kₓ).

**Theorem.** Expected O(m log₂(2+W/m)) comparisons suffice on every
input. The algorithm knows neither the lengths nor the best options.
In particular the bound is linear for W = O(m), allowing different
heavy tails in the two directions. Below we give a slightly smaller
weight as well. Assume m ≥ 1.

## Application to matroid optimisation

At x use the Boolean function f(S) that says S spans x in the
matroid, on keys other than x. On cheaper keys this detects a loss.
On dearer keys use the function f*(S) = ¬f(E' − S), where E' excludes
x. This is the spanning test in the dual and detects a win. Both
are monotone. This construction works for any Boolean threshold
query f, including [existence of a fully cheap hyperedge](../lower-bounds/PAIR_CERT.md).

For either function close S by adding every z redundant under
**all continuations**, meaning

    f(S ∪ T ∪ {z}) = f(S ∪ T)     for every T.

This is extensive and monotone. Adding a redundant key preserves
the entire function of T. Add all redundant keys one at a time
to see idempotence and preservation of the answer. This closure
is the largest possible if f must be recoverable from the closure
on every subset. Indeed if another closure puts z in the closure
of S, then S ∪ T and S ∪ T ∪ {z} have identical closures.

Thus the theorem finds the exact optimum with the displayed bill.
It also applies after preparation, for instance by fixing all known
predecessors present and all known successors absent in the cheaper
test and using the complementary test on the remaining keys.

The hidden choice can matter. For each of n separate threshold
queries on the same n keys ask whether at least half the keys are
cheaper. Put each target somewhere outside the key range, with the
side chosen independently. One direction has length zero and the
other has length at least n/2. Any prior fixed choice of one side
per target can incur quadratic total length. This illustrates the
parameter gap. The queries themselves are easy by selection.

The general matroid conjecture remains open. For example in an
unprepared balanced uniform matroid a linear number of middle
targets have both lengths linear. Moreover a preparation giving
bounded kₓ for a positive fraction would already allow a single
bounded scan in each direction to settle that fraction. The gain
here is an exact bound even for variable lengths on one instance,
without any further hypothesis on minors.

## How to choose

At stage i = 0,1,… take

    bᵢ = 2^(2^i),        pᵢ = 4^(−i).

Sample keys independently with probability pᵢ, shared across targets
and options, fresh at each stage. For each unfinished target use the
[capped closure scan](CLOSURE_SPAN.md#a-stopping-key-certifies-a-long-subsequence)
on each option over the sample. It either gives a stop witnessing
a legal sampled subsequence of length bᵢ or gives the full list of
greedy jumps. A jump is a key outside the closure of earlier jumps.

More precisely the primitive scans the whole sampled key set in the
option's direction. Compare its stop and its fewer than bᵢ preceding
jumps with the target. If the stop qualifies, the whole witnessing
subsequence qualifies, and this option times out. If absent or past
the threshold, retain just the qualifying jumps. These are exactly
the greedy jumps on the qualifying sample. Keys outside a public
subset may be put in the empty closure and ignored throughout.

If all options time out, advance this target to the next stage.
Otherwise choose the shortest completed jump list J and fix that
option. Two facts hold pathwise.

1. Reaching stage i > 0 implies kₓ ≥ bᵢ₋₁. Hence eventually every
   target finishes.
2. The selected list has size at most kₓ. If kₓ < bᵢ, an option
   attaining the minimum cannot time out and its greedy jumps form
   a legal subsequence. Otherwise every completed list is short enough.

For each selected option request the comparison of the target with
every key outside cl(J) in its public subset, guessing it does not
qualify. Learn **one graph for all stages** by
[correcting guessed comparisons](BUCKET_GRAPH.md). Coalesce duplicate
edges keeping one occurrence's guess. Adjoin all qualifying replies
to J. For qualifying set P the result lies inside P and its closure
contains P, so this is exact.

## Why committing on the sample is safe

Fix a single option and stage before seeing any coins. Pre-draw
samples even for unused stages. Scan the true qualifying sequence.
Whenever a key escapes the current sampled closure, count a trial
and expose its coin. A head adds a jump. Ignore redundant keys.
Stop counting at the (kₓ+1)st head or at the end.

The decision to count precedes the coin. The expected number of
trials is at most (kₓ+1)/pᵢ, by summing the expected head indicators.
**If this option is chosen here**, there were at most kₓ jumps.
Every qualifying key outside the final sample closure escaped at
its arrival, by monotonicity. So its entire contribution to wrong
guesses is at most the number of trials. If unchosen it contributes
zero. This argument never conditions the sampling estimate on being
chosen, and kₓ may be far below this option's own length.

For a fixed target sum over the constant number of options and all
possible stages through I, the least index with b_I > kₓ. The sum
of 1/pᵢ is O(4^I) = O(log₂²(2+kₓ)). The expected total mistakes
are therefore O(W). Conditional on the resulting graph use fresh
coins for correction. Jensen gives the claimed graph cost.

## Cost before repair

Write aᵢ for the number of active targets, uᵢ for sampled keys,
and K = Σ kₓ. The capped scans and the graph comparing their
outputs with their targets cost in conditional expectation

    O((aᵢ + uᵢ) log₂(2+bᵢ)) = O((aᵢ + uᵢ) 2^i).

Indeed the scan bound is O(uᵢ log₂(2+aᵢ bᵢ²/uᵢ)) per direction,
with empty sides free. The graph has O(aᵢ bᵢ) edges. The expected
key charge sums to O(m). For i ≥ 1 we have

    aᵢ ≤ min(m, K / 2^(2^(i−1))).

Sum the m bound through the first i with 2^(i−1) ≥ log₂(2+K/m).
It costs O(m log₂(2+K/m)). Thereafter the denominator squares each
time while 2^i doubles, giving the same bound for the tail. Since
K ≤ W this finishes the proof.

More generally take pᵢ = 1/(2^i (i+1)²). The key charge still sums
to O(m). Now the sum of inverse rates through I is O(2^I (I+1)²),
so the factor log₂²(2+k) in W can be replaced by

    log₂(2+k) (1 + log₂ log₂(2+k))².

## Checks

[ChoiceSpan.lean](../../LinearMatroid/ChoiceSpan.lean) proves monotonicity
of semantic redundancy, exact repair for a closure, the pathwise
escape bound, and the trial estimate by integer-weighted enumeration
for reciprocal-integer sampling. The capped scan, choice of stages
and end-to-end comparison analysis are written proofs.
[The test](../../scripts/check_choice_span.py) checks the two directions
and repair on threshold problems and exhaustively checks small sample
bills. It directly simulates greedy scans, where a stop is always a
greedy jump. The batched primitive may stop earlier using a subsequence.
