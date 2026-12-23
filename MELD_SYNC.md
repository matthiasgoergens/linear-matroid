# Online Sync Heap with destructive meld

See [the paper](paper/selection.pdf), section “Online synchronisation
with melds” ([proof source](paper/meldsync.tex)). This addresses the
meld direction in [Berendsohn, Gorbachev and Kozma, p. 4](https://arxiv.org/pdf/2608.07134#page=4).
The [single-queue note](SYNC.md) explains the batch operation.

For n operations, d silent delete-min requests and k observations
across all queues the deterministic total is O(n + d log(1+k)).
The laminar interpretation builds the tree bottom up, consuming both
children at a meld and enforcing an upper quota by silent deletions.
We allow observations on any currently live queue. Arbitrary retroactive
changes to a quota inside a consumed subtree are outside this model.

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

Run python3 -B test_meld_sync.py. The [Python prototype](meld_sync.py)
uses the recursive comparison solver for fresh branching trees.
Very deep branching inputs can reach Python's recursion limit.
The RAM bound concerns the paper algorithm.

[Lean](LinearMatroid/MeldSync.lean) proves preservation of both bags
and the exact path count for a synchronisation given correct old
states, evaluated fresh attachments and valid binomial layouts.
It also proves the global path budget for histories satisfying the
consumption rule. Building these histories from raw operations,
forest maintenance, and logarithmic amortisation remain written
arguments. The Python prototype is tested separately.
