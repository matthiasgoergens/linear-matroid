# Adaptive monotone probes give sublinear information on hard inputs

Use the hypothetical hard priors of [probe replay](PROBE_REPLAY.md).
After any preliminary P of expected O(n) comparisons, run a finite
adaptive comparison client with a certified sorted chain. Each
query compares a target with a current chain pivot. Allow certified
insertions as in that note. Include independent tapes in P.

**Theorem.** Suppose the expected number of queries is ≤ Cn.
If the pivot sequence can be partitioned into a fixed k nondecreasing
subsequences, the answer transcript T has H(T | P) = o(n).
The same holds for nonincreasing subsequences, or if we first
delete o(n) queries in expectation, chosen in hindsight. There is
no per-target cap. The chain may grow during the experiment.

For example, interleave a fixed number of left-to-right scans.
Choose every next target, threshold, scan and stopping time from
the replies so far. Even the scan identities can be forgotten.
This complements the fixed-batch theorem, which allows arbitrary
order but limits feedback.

## Proof

Use an independent sample S of floor(pn) labels, for fixed p > 0.
Condition on P, S and the true basis G. Give each target a proxy
by the extrema multiplicities of [§3](PROBE_REPLAY.md#3-fixed-requests-need-no-sampled-order).
This costs O(pn log₂(2/p) + log n) bits. Use the final tightest
brackets from all its probes. The bracket lemma and sample miss
estimate in §2 give o(n) expected exceptions, including final
chain labels. No cap on the number of queries enters that estimate.
Send their mask and let each exceptional label represent itself.
Every comparison now has the same answer with its representative.
In particular the representative never equals the pivot on a
requested test between distinct labels. Skip trivial self-tests.

Send the length Q and any deletion mask, with the actual answers
at deleted positions. For expected o(n) deletions this costs o(n)
expected bits. Indeed send counts with self-delimiting integers
and index the subset. For D marks in Q positions the log binomial
cost is at most D log₂(eQ/D), zero for D = 0. This is jointly
concave, so the same bound holds with expectations substituted.

At a retained query, colour its pivot by the length of the longest
strictly decreasing subsequence of retained pivots ending there.
This is known **before** answering. All past pivots are in the
current chain. Colours are at most k, and within each colour pivots
are nondecreasing since a decrease would extend the subsequence.

Within each (representative, colour) stream the bit [target < pivot]
can only change from zero to one. Send a single subset of the Q
times, marking the first one in each stream that ever reaches one.
The decoder computes the next target and pivot from earlier replies,
then the representative and colour. Return one if this position is
marked or its stream is already on. Deleted positions bypass this
rule and do not update it. The decoder can therefore reconstruct
all queries and all insertions without knowing the sample order.

There are ≤ k(|S| + exceptions) marks. For p small enough the
expected cost is O(kpn log₂(2+C/(kp))) + o(n), by the same subset
estimate. First let n grow and then p decrease to zero. Since S
was independent this proves H(T | P,G) = o(n). The record bound
I(G ; P,T) = o(n) removes G. Reverse the inequality for decreasing
scans.

In fact the colouring can be computed **separately per
representative**. Even its direction can be chosen in hindsight
with one extra bit per representative. Thus it suffices that after
pooling by representatives, for every sufficiently small fixed p
one can delete o(n) expected positions in total to get bounded
width on each pooled list, with a common k independent of p.
The global hypothesis avoids mentioning hidden data.

## Two consequences

* In [the high-entropy experiment](PROBE_REPLAY.md#4-generating-fresh-answers),
  for each fixed k it takes Ω(n) expected deletions to leave k
  increasing scans, and likewise for decreasing scans. Otherwise
  pass to a subsequence where the expected deletion fraction
  tends to zero. Equivalently a maximal packing of disjoint
  strictly decreasing subsequences of length k+1 has Ω(n)
  expected members, since deleting their union suffices. The
  same argument works in reverse.
* Sweep thresholds in increasing order. Ask an active target only
  when the posterior probability of yes is at least a fixed δ > 0,
  retiring on yes. The expected number of probes is ≤ n/δ since
  each produces conditional expected progress ≥ δ. The expected
  number of **no** answers is o(n), since each contributes at
  least −log₂(1−δ) bits of surprise for δ < 1. This applies to
  current-threshold probes. A [rollback](../prices/ROLLBACK.md) to earlier
  thresholds needs its own width bound. Even a yes may come too
  late for the desired exchange certificate.

[Lean](../../LinearMatroid/SweepReplay.lean) verifies the adaptive switch
code and its mark budget for arbitrary history-dependent stream
IDs. The pooling, colouring and entropy arguments are written proofs.
