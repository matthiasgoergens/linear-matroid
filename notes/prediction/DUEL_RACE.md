# A randomised test of two approximate bases

We can drop the logarithm under the square root in the
[deterministic duel](DUEL_SAMPLE.md) if we allow retries. For fixed
positive error radius k this gives **O(√d) expected comparisons**
on every input at distance d. Every elimination is certified. There
is no distributional assumption on the weights.

More generally put h = 3k+1 and m = √(dh). For d > 2k the expected
cost is

    O(m + min(m log(k+2), h log(m+2) (1+log log(m+2))²)).

In particular we can handle O(√n) predictions at fixed radius in
expected linear comparisons including exact repair, under a promise
that at least one prediction is good. As before, generating the list
is a separate problem.

## Two races

Use the same reduction to disjoint bases B,H of size d as in the
deterministic test. Choose q ≥ 4h with 2q ≤ d. If some set of size
at most 2q+h has nullity above 2k, use the earlier small restriction
algorithm. Otherwise the [useful row lemma](DUEL_SAMPLE.md#otherwise-there-are-many-useful-rows)
applies with t = 2q.

One trial proceeds as follows.

1. Draw ceil(16dh/q) labels uniformly with replacement from B ∪ H.
   Discard duplicates. If fewer than 2h−1 remain, retry. Select the
   2h−1 cheapest distinct labels. One side supplies at least h of
   these. Call that side H, swapping the names if necessary. Take
   any h of its selected labels as S and find their maximum w.
2. Start with U = B. While g(U) = r(U ∪ S) − |U| ≤ k, choose a
   uniformly random useful row x in U and compare it with w. If x
   is more expensive, remove it from U. Otherwise leave U alone.
   Stop after 8(k+1) attempts. If g(U) reached k+1, discard B.
   Otherwise retry from step 1 with fresh randomness.

Only unweighted information is used to identify the useful rows.
A row may be sampled more than once if it was left in U.

**Soundness.** Let E = B − U. Every label in S precedes every label
in E. Inspect just S ∪ E in the local B test. Greedy first contracts
U and then takes g(U) outsiders from S. Thus B misses at least g(U)
winners. We never have to tell whether the first sample was lucky.

## Why the two races finish

For a fixed input, call the cheapest q labels of the union the front.
The algorithm need never identify this set. Until we have 2h−1 distinct
front labels, at least q−(2h−2) remain. Since
q ≥ 4h, the chance of a new front label per
draw is at least q/(4d). The expected number of draws to collect
2h−1 is at most 8dh/q. Therefore step 1 puts w in the front with
probability at least 1/2.

Conditional on this event, at most q basis labels can precede w.
While the second race is active there are more than 2q useful rows.
More than half of them therefore increase g, even conditional on the
whole history. The expected time to k+1 increases is at most 2(k+1).
The attempt budget fails with probability at most 1/4. Together the two
steps succeed with probability at least 3/8 per trial. Linear selection
and a scan suffice in step 1, so the total expected cost in this
branch is O(dh/q + h).

Take q = max(4h, ceil(m)). If 2q > d, solve the whole reduced instance
directly since then d = O(h). Otherwise q = O(m). The small restriction
costs O(m log(k+2)) by merging or O(m + h log(m+2) (1+log log(m+2))²)
by prediction repair. This gives the stated bound.

The improvement comes from choosing S **before** asking which rows
are useful. We no longer need a single sample robust to all possible
cheap subsets. For instance, when every set of size at most a constant
fraction of d has nullity at most 2k, taking q proportional to d gives
O(k+1) expected comparisons for the entire duel.

## Lean scope

[DuelRace.lean](../../LinearMatroid/DuelRace.lean) proves the certificate
directly against global greedy errors. It also proves a finite counting
version of the waiting-time bound. With D equiprobable outcomes per
step, remaining target a, and conditional expected decrease at least
p/D until completion, the number of unfinished strings of length n
times np is at most D^n D a. In the second race the number of options
can vary. Take D a common multiple of the possible counts and 2,
repeating each option equally often at each state. The application
of this abstract bound to the two samplers and the overall comparison
analysis are written proofs.

[Batching the first race](DUEL_BATCH.md) lets O(n) predictions share
the same linear budget at fixed radius.
