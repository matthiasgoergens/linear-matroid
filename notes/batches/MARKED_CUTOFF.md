# Finding a boundary when only some keys can be tested

Suppose a list mixes jobs with other events. At a job we can compute
one bit given the *set* of preceding events and jobs. The answers
on the jobs are yes up to a cutoff and no thereafter. Can we find
the successful jobs without sorting the list? The predicate can be
different at each job. There is no test at an ordinary event.

**Theorem.** For lists of total length L on n shared keys in a
strict order, expected O(n log₂(2+L/n)) comparisons suffice for
all answers. Each list is a set of keys with a marked subset.
Membership in the lists and marks are given. Evaluating a test from
its key and local predecessor set costs no comparisons. Only the
actual order needs to obey the prefix promise.

## One list

Take a median of **all** remaining keys. Partition at the median,
including it on the left. Test the last mark on the left and the
first mark on the right, when present. Locate them by scans and
compare them against the remaining keys to get the exact predecessor
sets, including the already discarded cheaper part.

If the left test passes, the whole left side is decided. Otherwise
a failed left test settles the right. An unmarked side needs no
work. Recurse on at most one side, stopping directly at size one.
This costs linear comparisons by geometric decay. A pivot chosen
from the marks alone could scan the same large mass of ordinary
keys repeatedly.

## Many lists

Ignore lists with no marks. Put s = max(1,⌈L/n⌉) for n positive.
In each list of size m sample s keys uniformly with replacement.
Learn all comparisons between those samples and the list in one
[graph batch](BATCH_SELECTION.md#a-graph-with-few-surprises).
There are at most sL edges. This orders the distinct samples and
partitions each list into open gaps.

Test every marked sample and the first and last marks in each
nonempty marked gap. The latter are found by two shared
[extrema batches](../../THEORY.md#verification-and-sampling)
with O(L) sets since the gaps are disjoint within each list.
A second graph batch of O((s+1)L) edges gives the predecessor sets
for every test. The total expected cost so far is O(n log₂(2+L/n)).

Equal answers at a gap's endpoints settle it. At most one gap per
list has mixed answers. Run the single-list algorithm just there,
carrying along all cheaper keys as a fixed set.

If a mixed gap exists, it contains both the last yes and first no
of the *original* marked list. In particular the last yes is a
fixed key independent of the draws. If there is no such key there
is no scan. Starting at this key and walking in either direction,
the probability of k consecutive unsampled positions is at most
((m−k)/m)^s for 1 ≤ k ≤ m. Thus the expected scan length is at most

    2 Σ_{j=0}^{m−1} j^s / m^s ≤ 2m/(s+1).

Sum over lists to get O(n). On a broken promise one can skip lists
with several mixed gaps and verify the final proposal separately.
The expected scan estimate is for promised inputs.

## Application to arbitrary reference bases

Use the two orientations of [row probes](../projections/ROW_PROBES.md).
For each group G mark its rows in a candidate list D_G containing G.
At b test whether b raises rank over B − G together with all cheaper
list members. Suppose the actual winning rows form prefixes and
every such test agrees with global membership. The theorem solves
the instance with the above bound for L = Σ |D_G| over both copies.
Use a final verifier and a fallback if the promises are unknown.

For example, e=d=0 suffices if each D_G contains the greedy winners
of M/(B − G). Indeed these winners span the corresponding projected
prefix at every cut. More generally each losing row only needs its
own cheaper spanning witnesses inside the list, while a winning row
that passes the full probe still passes after shrinking the list.
All nonloops suffice when d=0. As in
[release queues](../projections/RELEASE_QUEUES.md), bounded groups
can be handled separately by active spans without charging their
list lengths.

This drops the uniformity hypothesis of the bottleneck algorithm.
For instance take a direct sum of two parallel pairs {a,x}, {b,y},
reference rows a,b in one group, and order x,a,y,b. Both rows lose,
yet at a the projection still has one rank to fill. The reversed
dual rows x,y also both lose. The marked test works on both sides.

[ReleaseQueues.lean](../../LinearMatroid/ReleaseQueues.lean) proves
the adjacent-mark observation and the finite power-sum bound by
induction. The batching and expectation arguments are written proofs.
