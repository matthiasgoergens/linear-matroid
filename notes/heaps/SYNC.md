# Sync heaps without soft heaps

**Yes, including the online trade-off.** Use the [elementary offline
evaluator](../../shy/README.md) in the synchronization scheme of Berendsohn,
Gorbachev and Kozma, [The Sync Heap, §3, Theorem 3.1](https://arxiv.org/pdf/2608.07134#page=10).
There is a second dependency to check. Their Lemma 3.2 invokes
[Sandlund and Zhang's selectable heaps](https://arxiv.org/abs/2011.11772),
whose general construction uses heap-ordered tree selection. We can
avoid that entire dependency. The restricted interface needed here
admits a direct binomial-forest implementation with ordinary linear
selection. There is no decrease-key operation.

The [Lean proofs](../../FORMAL.md) cover the core reduction, rank sweep and
comparison charges detailed below. We make no priority claim. The block synchronization
and time trade-off are from the paper. The descending-rank sweep below
is an alternative way to supply its batch operation.

## Restricted selectable heap

Store a forest of heap-ordered binomial trees. A rank-r tree has 2^r
nodes. Its root has one child of each rank r−1 through 0 in decreasing
order. Link two equal-ranked trees by making the larger root the new
first child of the smaller root. All keys are strictly ordered, with a
global occurrence index to resolve ties, even across batches.

Maintain at most one root per rank and cache the minimum root. Inserting
a singleton uses ordinary binary carries, with constant work per link.
Use an array of root slots, extending geometrically if needed. The
minimum of the old cached minimum and the new item remains a root.
With potential a suitable constant times the number of roots, insertion
costs O(1) amortized because each link decreases the root count by one.
Finding the minimum costs O(1), including an empty check.

### How to remove the b smallest of m keys

Return immediately for b=0. For 1 ≤ b ≤ m do the following.

    kept = empty
    for r from floor(log2 m) down to 0:
        candidates = copy of kept
        if there is a root of rank r: append it to candidates
        for v in kept: append the rank-r child of v to candidates
        kept = the smallest min(b, |candidates|) members of candidates

Maintain one temporary child-list cursor per retained node. Each new
node starts with its highest-ranked child. Each old retained node advances
its cursor once per round. This is possible because all its children
have consecutive ranks. No search down a child list is hidden in a step.
Filter the candidates in linear time by ordinary deterministic selection
and partitioning. Even this selection primitive can be supplied by the
offline evaluator itself. Insert all candidates and silently delete the
unwanted number of maxima by reversing the strict order. This call is
independent of the online data structure.

**Invariant.** After round r, kept comprises the b smallest nodes among
*all nodes of rank at least r*, or all of them if fewer exist.
For the induction, every rank-r node is either a root or the child of
a higher-ranked node. A higher-ranked node already excluded from kept
has b smaller competitors. These competitors also beat every one of its
children. Thus nothing missing from candidates can belong to the new
answer. At rank zero the invariant gives the exact desired set.

**Cost.** The number of nodes of rank at least r is at most m/2^r.
For instance, take each such node together with its child subtrees of
ranks strictly below r. These disjoint pieces have size 2^r. Therefore
the number of candidates in a round is at most both 2b+1 and m/2^r.
Summing over r costs O(b(1+log₂(m/b))). Below the split at log₂(m/b)
each round costs O(b), and above it the geometric tail costs O(b).
This bound includes empty root-slot checks and the initial rank scan.

**Rebuild.** Mark the b selected nodes. They are ancestor-closed by
heap order. Collect every unmarked root and every unmarked child of a
marked node as an intact binomial tree. They cover precisely the
survivors. The total degree of the selected nodes is the sum, over
r ≥ 1, of the number of selected nodes of rank at least r. This is at
most the sum of min(b,m/2^r), again O(b(1+log₂(m/b))). Hence listing
the trees, clearing the old root slots, consolidating by rank, and
recomputing the minimum all fit the bound. Each link reduces the number
of trees, and the final root count is O(1+log m), also within the bound,
so the potential increase is covered. The ejected items are returned
in arbitrary order. No enumeration of all surviving nodes is required.

## The online interface

Buffer inserts and silent delete-mins between observations. Maintain the
logical size in constant time so a pop on an empty logical heap can be
ignored. At a find-min or reveal-deletions observation, let X be the
previously synchronized heap, S the buffer and b its number of successful
pops. Run the offline evaluator on S **from empty**, ignoring local
underflows. Partition the inserted occurrences into D (locally deleted)
and F (locally surviving). Then

1. Insert D into the binomial forest holding X.
2. Remove the b smallest from that forest. Append them to the pending
   deletion list.
3. Insert F and clear the buffer.

Return the cached minimum for find-min. For reveal-deletions return
and clear the pending list. **A find-min must not clear that list.**
This matches the paper's two observation types. An interval with no
successful deletions just contributes inserts.

To prove the update, imagine an empty local heap and a second heap
initially holding X. Feed arrivals to the first heap. For each successful
global pop, transfer the local minimum to the second heap if available,
then pop from the second. This pops the minimum of the union, since
the only competing key from the local heap is its minimum. The second
heap's size never increases across a whole step. Consequently it always
holds the largest items seen by that heap at its current size. This is
preserved by a transfer followed by a pop, or by a pop alone. At the
end it has seen X and D, and lost precisely the b smallest of their
union. The local heap holds F. In particular b can exceed |D|, but
cannot exceed |X|+|D|. The update gives the exact state and the exact
newly deleted set, even for a buffer starting with deletions.

## Total cost

Write n for operations, k for observations and d for silent deletions.
Each buffered occurrence participates in at most one offline computation
and one insertion into the forest. Each reported item is charged once.
With bᵢ successful deletions since the previous observation, the total
amortized work is bounded by

    O(n + Σᵢ bᵢ log₂(n/bᵢ)),

omitting empty batches. To obtain the online charge in the paper, for
each positive bᵢ use

    bᵢ log₂(n/bᵢ) = 2 bᵢ log₂ i + bᵢ log₂(n/(i² bᵢ))
                   ≤ 2 bᵢ log₂ i + n/i².

The last terms sum to O(n). Thus the total is O(n+d log₂(1+k)),
including zero observations. The algorithm never needs to know n, d or
k in advance. In particular no final observation need be manufactured
for an unobserved suffix. This is an amortized bound, with potentially
large latency at an observation. It counts ordinary RAM work using
constant-time comparisons and word-sized indices as well as key
comparisons. Removing the RAM assumptions still gives the comparison
bound.

## Executable example and formal scope

The [Python implementation](../../shy/sync_heap.py) uses only strict key
comparisons. Equal keys leave in insertion order. None denotes an empty
minimum. The following runs from the repository root.

```python
from shy.sync_heap import SyncHeap

h = SyncHeap()
h.insert(4)
h.insert(8)
assert h.find_min() == 4
h.delete_min()            # succeeds globally, underflows locally
h.insert(2)
assert h.find_min() == 2
h.delete_min()
assert sorted(h.reveal_deletions()) == [2, 4]
assert h.find_min() == 8
assert h.reveal_deletions() == []
```

Run `python3 -B shy/test_sync_heap.py` for reference comparisons,
including exhaustive short traces, ties, every batch size on small
forests and checks on the cost of repeated observations.

In Lean, [Decision.evaluate_correct](../../LinearMatroid/Select.lean) supplies
the buffered evaluator and the same family of decision trees implements
the selection primitive. [Sweep.batch_correct](../../LinearMatroid/Sweep.lean)
proves the removed bag and the logical complement.
[Decision.observations](../../LinearMatroid/Epochs.lean) proves every report
and the final state under the layout invariant. Decision.comparison_calls
bounds the combined selector and buffer depths over the actual epochs.
It omits the work to maintain layouts. The link, rebuild and cached
minimum costs above are written amortised arguments. The Python code
has separate tests. No source-level Python verification is claimed.
