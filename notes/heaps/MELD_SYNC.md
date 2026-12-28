# Online Sync Heap with destructive meld

See [the paper](../../paper/selection.pdf), section “Online synchronisation
with melds” ([proof source](../../paper/meldsync.tex)). This addresses the
meld direction in [Berendsohn, Gorbachev and Kozma, p. 4](https://arxiv.org/pdf/2608.07134#page=4).
The [single-queue note](SYNC.md) explains the batch operation.

For n operations, d silent delete-min requests and k observations
across all queues the deterministic total is O(n + d log(1+k)).
The laminar interpretation builds the tree bottom up, consuming both
children at a meld and enforcing an upper quota by silent deletions.
We allow observations on any currently live queue. Arbitrary retroactive
changes to a quota inside a consumed subtree are outside this model.

## What is tight?

**Meld gives an upper bound.** The matching worst-case lower bound
already holds with one queue and zero melds. It gives no separate
lower bound on the price of a meld. The [original multiple-selection
argument](https://arxiv.org/pdf/2608.07134#page=12) even allows the
observations to be find-min alone. Our Lean proof uses reveal-deletions.

Here is why unordered reports suffice. Insert bk labelled items in
fixed order, arranged in b rows of k items. Secretly permute each row
independently. Give the item in column i of permuted row j rank ib+j,
starting at zero. Repeat k times, silently deleting b minima and then
revealing them. The report in round i contains exactly one item from
each row. Its row label tells us where to put it, so we recover every
permutation despite getting no order within any report.

A binary decision tree therefore needs at least (k!)^b leaves. For
k = 2^(ℓ+1), the last k/2 factors of k! are each at least 2^ℓ.
Hence twice the depth is at least bkℓ. Here d = bk, n = 2bk+k.
For b, ℓ ≥ 1, [MeldTight.matching](../../LinearMatroid/MeldTight.lean)
gives the explicit inequality

    n + d floor(log₂(1+k)) ≤ 12 depth.

This is a family of worst cases. Some operation counts or schedules
are easier. For example, an arbitrary number of silent deletions with
no observations requires no key comparisons.

## Where the upper bound comes from

The key count is global. If a synchronisation reaches i previous
observations, evaluate all fresh branches offline. For i positive,
the rest has i−1 binary joins and 2i−1 paths for ordinary Sync Heap
updates. Each previous observation can be reached only once. Thus
at most 2k paths need such updates, even if there are millions of melds.

~~~python
from meld_sync import MeldSyncHeap

a, b = MeldSyncHeap(), MeldSyncHeap()
a.insert(2)
b.insert(9)
assert a.find_min() == 2
assert b.find_min() == 9
b.delete_min()
a.meld(b)
assert a.find_min() == 2
assert a.reveal_deletions() == [9]
assert len(b) == 0
~~~

The example shows why deletions below a join must stay on their
own branches. The donor becomes reusable. Pending reports travel
with the heap. Ties use global insertion order.

Run python3 -B scripts/test_meld_sync.py. The [Python prototype](../../scripts/meld_sync.py)
uses the recursive comparison solver for fresh branching trees.
Very deep branching inputs can reach Python's recursion limit.
The RAM bound concerns the paper algorithm.

## Lean proof map

* [MeldTrace.correct](../../LinearMatroid/MeldTrace.lean) compares buffered
  execution with immediate execution at every observation and for both
  final bags. The syntax consumes both children at a meld. It flushes
  two old paths at their join, so their deletions cannot cross branches.
  An entirely fresh side contributes its survivors as arrivals and keeps
  its pending deletions separate. [MeldFresh](../../LinearMatroid/MeldFresh.lean)
  justifies using the executable classifier here.
* [MeldUnique](../../LinearMatroid/MeldUnique.lean) propagates distinct
  occurrence ranks after tie-breaking. [MeldLedger](../../LinearMatroid/MeldLedger.lean)
  derives the path count, total local input size and deletion budget
  from the history. [MeldCosts](../../LinearMatroid/MeldCosts.lean) sums the
  logarithmic charges by an integer argument in place of concavity.
* [MeldForest](../../LinearMatroid/MeldForest.lean) builds a valid rank sweep
  from a binomial forest and rebuilds the complement of its winners.
  It counts visited nodes of the link history to bound boundary work.
  [MeldPotential](../../LinearMatroid/MeldPotential.lean) pays for links and
  shorter-array scans and proves the root and cache minimum rules.
* [MeldWork](../../LinearMatroid/MeldWork.lean) charges local decisions, links,
  scans, sweep candidates and boundary visits. [MeldTrace.online](../../LinearMatroid/MeldRun.lean)
  combines correctness and a costed forest run for one history.
  [MeldTrace.queues](../../LinearMatroid/MeldQueues.lean) includes output
  volume and sums over the nonempty operation histories of all remaining
  queues. With global counts the bound is 58201 n + 16400 d (2 + floor(log₂ k)),
  using Lean's log₂ 0 = 0. Reports are indexed in branch order.
* [MeldLower](../../LinearMatroid/MeldLower.lean) counts distinct outputs,
  [MeldBlocks](../../LinearMatroid/MeldBlocks.lean) derives their membership
  from actual deletes and reveals, and [MeldTight](../../LinearMatroid/MeldTight.lean)
  instantiates the same program syntax as the upper bound.

The upper theorem is about explicit charges. Some selectors use
existence proofs for decision trees. The forest proof models rank
slots, links and scans, leaving concrete storage allocation, array
growth, cursor operations and scheduling interleaved branches to the
implementation. It does not certify native running time or the Python
code. The lower theorem concerns binary decision depth.
