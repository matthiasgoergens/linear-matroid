# Charge a missed label one level down

[Reusing samples across retries](BATCH_STACK.md) handles recursive approximate children locally and isolates interference from discarded calls.

[Bounding the information in old batches](BATCH_MEMORY.md) removes another logarithm from the menu loss factor for arbitrary matroids.

[Delayed winners](BATCH_DELAY.md) separate the weighted counts of all and never-sampled winners within one binary call.

The [local ratio](BATCH_COMPRESSION.md#even-averaging-over-the-sample-does-not-imply-1)
can be arbitrarily bad. Instead, count a failure **in its sampled
child**. This gives a different sufficient condition for removing
the entire growing factor from the batch theorem. It involves how
late in a retry sequence winners are found. There is no hypothesis
on local ranks or on the ratio of losers to winners in a batch.

Use [whole batches](BATCH_REBUILD.md#geometric-retries), including
the fair retry coin even for empty batches. Minimise with a strict
order. The following analysis follows one genuine plan. All
recursive sampling is fresh and the local procedure ignores blank
positions. In particular a label absent from a call has no influence
on its solution through the public schedule.

## Inserting one label

At one trial let V be the outsiders, T the rows and S a Bernoulli
q-sample of V. All spans include the current contraction. The
sampled child returns K covering S, so each member x of S is
spanned by K and the rows P(x) cheaper than x. Write L for the
labels y of V outside the span of K and P(y).

Assume the child is nonterminal. Number its trials from zero.
Let Bᵢ count current outsider winners in the child's failed batch
at trial i, zero if that trial is never reached. Let Uᵢ count only
those among Bᵢ **never sampled into a grandchild** in trials 0
through i inclusive. For 0 < q < 1,

    E |L| ≤ ((1−q)/q) Σᵢ (1−q)^(−i−1) E Uᵢ.                 (1)

**Proof.** Fix y. In a run with y absent from S and y in L, let D
be the union of earlier batches contracted by the child at some
trial, and H the cover returned by that trial's grandchild. Look
for the first trial i where y escapes D, H and P(y). There is one
since the final D and final H are both included in K.

Insert y into S. Keep the same coins on other labels and force y
out of the first i+1 grandchild samples. Since the earlier tests
of y against D and H passed, no earlier batch changes. At i the
test fails. Moreover y **wins** on the child's current instance.
Indeed K contains D and covers all of S in the original run.
If the earlier active outsiders, D and P(y) could span y, substitute
K and the cheaper rows for each earlier outsider. This would cover
y, contradicting y in L. Hence the inserted y contributes to Uᵢ.

For precision, condition on all tapes except the membership coin
of y in S and its grandchild inclusion coins. The absent run
ignores all these grandchild coins. Whenever it gives the event
above with first trial i, the present run counts y with probability
at least (1−q)^(i+1) conditional on presence. The absent/present
odds are (1−q)/q. Sum the resulting inequality over i and y.
The trials can have different contractions. Nothing requires a
sampled optimum to be stable under changing one label.

At a terminal child use E |L| ≤ 6d/q from the
[batch estimate](BATCH_REBUILD.md#a-bound-on-the-batch-that-depends-on-its-true-winners),
where d is the current number of outsider winners.

## The accounting over the entire recursion

Follow only the calls whose seeds survive. At a trial, on retry
follow the residual instance and on stop follow the sampled child.
This gives a single path. Its outsider count never increases. A
retry decreases it by at least the number of current winners in
the batch. All batches on this path enter the answer, as does the
terminal solution. Calls discarded on retry are still charged for
comparisons exactly as in the batch proof.

In the following sums over calls, count each entry at a new depth
once, including its whole sequence of retries. Write d₀ for the
initial outsider count. Then

    E Σ_calls Σᵢ Bᵢ ≤ 2d₀.                                    (2)

Indeed every trial independently retries with probability one half
after the batch is known. Only the retry decreases need be charged,
and they telescope.

Apply (1) at every reached trial above the last nonterminal depth,
conditioning just before sampling. The sampled child enters the
path with probability one half independent of its entire execution.
Thus for q = 1/32 the expected total number of returned seeds is at
most

    (1 + 12/q)d₀ + 64 E Σ_calls Σᵢ (32/31)^i Uᵢ.               (3)

Here Uᵢ concerns the call's own trials and their samples. One may
omit the root from this second sum. The last nonterminal depth has
an expected two trials, costing at most 12d₀/q in expectation, and
the terminal answer costs at most d₀. All sums are nonnegative.

**Consequence.** It suffices that the exponentially weighted sum
in (3) is O(d₀). By (2) this holds if the trial index of a winner
drawn from the expected batch counts has bounded exponential
moment at 32/31. For example, write fᵢ for the expected sum over
reached calls of their trial-i winner counts when the first i retry
coins within that call are forced to continue. If fᵢ ≤ A λ^i f₀
for fixed A and λ < 31/16, then the sum is at most

    A f₀ Σᵢ (16λ/31)^i ≤ 2A d₀ / (1−16λ/31).

This uses independence of the retry coins and the decision to
enter the call. The growth test is only sufficient. Keeping U
instead of B in (3) may help if most late winners were sampled
earlier.

For benchmark plans satisfying the bound uniformly on sampled
releases, [the menu result](BATCH_REBUILD.md#result) now takes
d_B(X) ≤ Cn/ℓ with **no growing divisor** beyond ℓ. No algorithmic
change is needed. In the transfer argument replace the expected
seed bound by (3) and use the same comparison caps and validation.
This would still leave the general problem of preparing the menu.

## Why the index matters

A missed label need not fail on the first child trial. Use binary
unit rows z,e and outsiders y=z, x=z+e, h=z in the order
y,e,x,h,z. Take S={x,h}. A grandchild sampling just h returns
{h} at an exact solve, which covers x and would cover y. Retry
with the empty batch as many times as desired. A final grandchild
sampling just x returns {x}, covering h but missing y. The child
stops with K={x}. This is possible at every index, though its
probability decreases geometrically. It does not refute the
moment condition.

The gap in (2)–(3) is real as an accounting issue. The crude
bounds E Bᵢ ≤ d₀ 2^(−i) **per call** and (2) across J depths
alone allow all the mass near log₂ J. One needs information about
the process that produces the batches, or a different coupling.
The local counterexample from the previous note occurs immediately
above a terminal solve, where the present accounting already pays
a constant times d₀ for the entire depth.

[Lean](../../LinearMatroid/BatchInsertion.lean) verifies the
reinserted winner, final failure, odds identity and local credit
inequality. The coupling and path summation are written proofs.
[Exact enumeration](../../scripts/check_batch_insertion.py) checks
the inequality separately by first failure index for three trials
with forced final stop and exact grandchildren on small binary
instances. It includes the delayed example.
