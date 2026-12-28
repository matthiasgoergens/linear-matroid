# Elementary linear-time shy-heap evaluation

**Result.** Given an offline sequence of insertions and delete-mins,
return the surviving occurrences, with no requirement to return the
individual deletion answers. There is a deterministic worst-case linear
algorithm using only comparisons, counters, array operations, and ordinary
sorting and exact queues on **at most 256 items**. In particular we need
neither randomisation nor a soft heap. Ties are resolved by insertion index.

The linear bound was known. The point here is the elementary construction
asked for in [the research notes](../notes/heaps/HEAPS.md). See
[Matthias Görgens's solution](https://cs.stackexchange.com/a/171695/50292)
and [Berendsohn, Gorbachev and Kozma, §2](https://arxiv.org/pdf/2608.07134v2)
for soft-heap approaches. This is a separate derivation. We have not
established priority. It solves the offline application only. In particular
it supplies no online reporting interface.

See also the [bin variant](BINS.md), which uses one rounding rule and
certifies at least r − 3h survivors across h bins.

The [packet variant](PACKETS.md) uses rank 12 of 16 and a deletion
counter. [Partition alternatives](PARTITION.md) covers quantiles, random
pivots and the transition to arbitrary packets.

The [Lean proof guide](../FORMAL.md) covers end-to-end comparison
proofs for the raw-word and tree variants, and [SYNC.md](../notes/heaps/SYNC.md)
explains the online extension.

## The algorithm in one page

Give each insertion a bit. A 1 inserts the item and grows the collection.
A 0 inserts the item and immediately deletes the minimum. Section 1 below
converts arbitrary traces to this form. The number of ones is the final
size r. The input length n counts insertions.

    solve(word):
        if n ≤ 256: simulate exactly and return the survivor mask
        if 2r < n: orient by reversing time, flipping bits and reversing
                   the key order (undo by reversing and complementing the answer)

        split the oriented word into consecutive blocks of 256, last possibly shorter
        for each block, simulate it exactly from an empty collection
            D = items deleted locally, sorted heaviest first
            F = items surviving locally, sorted lightest first
            append positions 1,5,9,... of D as zero bits to a new word
            append positions 4,8,12,... of F as one bits to that word

        solve the new word recursively
        for each of the original D and F groups separately:
            if any of its representatives survived the recursive call:
                mark its lightest surviving representative and
                every heavier member of that same group

        contract all marked occurrences from the oriented word
        solve this residual word recursively and adjoin the marked items
        undo orientation if necessary

The two calls are on the sample and on the residual, respectively. Do not
discard an unmarked item merely because its representative lost. The two
calls can overlap. The key to the running time is that their **combined**
length is at most 7n/8. Reorientation is an involution used at most once
per call since it changes r to n−r.

## 1. Canonical word, reversal and contraction

For raw operations ignore unsuccessful deletes. Let h_i be the collection
size after insertion i and all subsequent deletes before the next insertion
(or the end), with h_0 = 0. If we are allowed to delete arbitrary items,
the possible final sets S are exactly

    |S| = h_n,        |S ∩ [1,i]| ≤ h_i for all i.

Necessity follows from the number of live items. For sufficiency, protect S
and always delete outside it. Each bound ensures enough disposable items
at the end of its deletion run, hence throughout that run.

Delete-min gives the maximum such set in the following precise sense.
At every threshold, the number of items above it is as large as possible.
An insertion increases this count by a fixed indicator, and a delete-min
maps the count to its minimum with the new queue size. Both operations
preserve dominance over any other execution. Counts at all thresholds
identify the surviving occurrences uniquely in the fixed strict order.

Replace h_i by c_i = min_{j≥i} h_j. This preserves feasible sets since
prefix counts are nondecreasing. The c_i start at zero, end at h_n and
have increments 0 or 1, since h_i ≤ h_{i−1}+1. These increments are the
canonical word. The feasible family, hence also the exact answer, is
unchanged.

**Dual orientation.** Taking complements converts prefix upper bounds c_i
to prefix lower bounds i−c_i. Their total is n−r, so reversing positions
gives upper bounds (n−r)−(i−c_i) on prefixes of length n−i. The new word
is the old word reversed with its bits flipped. Reverse the whole strict
key order as well. The optimal complement maximises the number of small
original items at every threshold, precisely when the original optimum
maximises the number of large items. This justifies the orientation rule.

**Contraction.** Suppose I is certified to survive. To optimise subject to
retaining I, subtract |I ∩ [1,i]| from each c_i, take suffix minima again,
and remove I's positions. This is exactly the residual feasible family,
since adding I back restores the original constraints. Subtracted
capacities are nonnegative by feasibility of I. At a removed position the
un-normalised increment is 0 or −1, so the suffix-minimum increment is
zero. The remaining increments are bits. The old optimum remains feasible,
so the residual answer is the original optimum with I removed.

An equivalent right-to-left scan is convenient. A marked zero creates one
unit of debt. A marked one disappears. Each unmarked one pays a pending
unit if possible, becoming zero in that case. Unmarked zeros stay zero.
Indeed if a_i are the subtracted capacities, the excess
a_i − min_{j≥i} a_j propagates backwards by subtracting the current
increment and flooring at zero. This is exactly the debt update.

## 2. Exact action of a block on an unknown incoming collection

Here is the main simplification. For a block simulated from empty, let D
be its local deletions and F its local survivors. For **every** incoming
collection Q, the final set after that block is

    F ∪ the |Q| largest items of Q ∪ D.

Thus the block may be replaced by two consecutive groups. First process D
with one delete-min per insertion, then insert F with no deletions. The
order inside either group is immaterial. Equivalently insert all D before
performing all |D| deletions. Both ways retain the |Q| largest of Q ∪ D.

**Proof.** Fix any threshold t. Track the count q of incoming items ≤ t.
If a = number of members of D above t and f = number of members of F
at most t, the outgoing count is

    (q − a)₊ + f,         where u₊ = max(0,u).

Induct through the original block. Initially a = f = 0. An insertion of
an item ≤ t increases f by one. Other insertions leave the formula alone.
For each deletion, if f is positive both counts fall by one. Otherwise
the empty-start execution must pop a key above t, so a increases by one
and the other count falls by one floored at zero. These updates prove the
formula. The replacement has the same counts for every t and therefore
the same set. Each canonical zero has an insertion before its pop, so the
local execution can never underflow. ∎

The argument concerns block **outputs** only. The intermediate histories
and the identities of the popped items at particular steps can differ.

## 3. Compression preserves a one-sided inequality

Use the replacement in §2 throughout. Call each D or F group a phase.
A D phase inserts its entire group and then does all its deletions.
Even for the compressed word we can use this batched interpretation.

At threshold t let q count keys ≤ t in the original simulation and let p
be the corresponding count in the compressed simulation. At **every phase
boundary** and every threshold,

    q ≥ 4p.

Initially both vanish. At a D phase with a members above t, the sampled
group has exactly ⌈a/4⌉ above t, since it takes positions 1,5,9,... from
the heavy end. The counts become

    q' = (q − a)₊,         p' = (p − ⌈a/4⌉)₊.

At an F phase with f members at most t, the sampled group has exactly
⌊f/4⌋ at most t, so

    q' = q + f,            p' = p + ⌊f/4⌋.

Both preserve q' ≥ 4p'. Opposite rounding is essential. In particular,
a group D of length one still gets a representative. A group F of length
three gets none.

## 4. Lifting actual identities

Take any surviving representative x. From the end of its own phase
onwards, the compressed queue always contains at least one item ≤ x,
namely x. Thus the original queue has at least four items ≤ x at each
of those boundaries.

In the original **batched** execution, x and every heavier y in its group
were inserted before any deletions in that phase. If x or such a y were
ever popped, the queue at the end of that deletion phase would contain
zero items ≤ x. This holds because the popped item was a minimum and no
insertions intervene before the phase ends. Contradiction. By §2 all these
items also survive the original unbatched word.

It is important to check the boundary **between D and F**. An F group
could replenish the count after losing the item in D. A count bound at
whole-block ends alone would not justify the argument.

## 5. Cost

Write b = ⌈n/256⌉ for the number of blocks, m for the representative count,
and r' for the number of survivors of the compressed word. Summing over
the blocks gives

    m  = ∑ (⌈|D|/4⌉ + ⌊|F|/4⌋) ≤ n/4 + b
    r' = ∑ ⌊|F|/4⌋ ≥ (r − 3b)/4.

In either type of group with z surviving representatives, the lifted
heavy prefix has at least 4z−3 elements. The representatives are spaced
four apart, and the highest may be at position one. This lower bound
also holds for an empty lift. There are at most 2b groups, so

    |I| ≥ 4r' − 6b ≥ r − 9b.

The bound on misses is **aggregate**. Items surviving from D may displace
items from F in a different block. The two recursive lengths satisfy

    m + (n − |I|) ≤ n/4 + n − r + 10b
                   ≤ 3n/4 + 10b ≤ 7n/8

because after orientation r ≥ n/2, and n > 256 gives b ≤ n/128.
Thus both calls are strictly smaller, justifying the recursion and the
use of their exact answers by strong induction. The sum of all input
lengths is at most 8n. The local work is linear in each length since all
sorting and ordinary heap operations are confined to constant-size blocks.
The raw conversion is linear in the number of operations. Total worst-case
comparisons and RAM work are linear, with O(n) auxiliary space using
arrays, constant-time key comparisons and word-sized indices.

## Worked example

Write G(x) for insert and R(x) for insert followed by delete-min. Force
one compression round with blocks of ten so we can see everything. The
real implementation would solve this small input directly.

    A   R(0)  R(-1) G(1)  G(2)  G(3)  G(4)  G(5)  G(6)  G(7)  G(8)
    B   G(10) R(12) R(14) G(16) R(18) R(20) G(21) R(22) R(23) G(24)

Run each row from empty. The table shows groups in decreasing order,
with the sampled items in bold. Within F we count from the right.

| Block | D | F |
|---|---|---|
| A | **0**, −1 | **8**, 7, 6, 5, **4**, 3, 2, 1 |
| B | **20**, 18, 16, 14, **12**, 10 | **24**, 23, 22, 21 |

Although 10 was deleted locally, in the full run the first delete in B
removes 1. In fact all six deletes in B hit items from A. We can check
the answer by hand here. The algorithm only needs to run the small word

    R(0) G(8) G(4) | R(20) R(12) G(24)

After A the small queue holds 4 and 8. Then 20 kicks out 4, 12 kicks
out 8, and 24 joins. The survivors are 12, 20 and 24.

Why trust 12? At threshold 12 the large queue enters B with eight
items at or below the threshold, the small queue with two. B's D group
has four keys above 12, represented by 20 alone. After the batched
deletions there are four low items in the large queue and one in the
small queue. Had the large queue popped 12 or anything heavier during
that batch, it would have ended the batch with no low items at all.

So we certify 12, 14, 16, 18 and 20 from B's D, and 24 from its F.
The guarantee stops at the group boundary. The proof for 12 says
nothing about 21, 22 or 23, which enter in a different phase.

Contract those six certified survivors. For instance R(12) disappears
and uses the growth slot of G(10), turning it into R(10). The residual
solution is 7, 8, 10, 21, 22 and 23. Adjoining the six certificates
gives the twelve largest keys in this example. In particular **8 lost
in the sample and survived in the original**. This is why the second
call retains every uncertified item.

## Checks

[shy.py](shy.py) implements the construction, including the raw API.
From this directory run the following with Python 3.10 or later.

```python
from shy import evaluate
assert evaluate([2, 1, 3, None, None, 4]) == [False, False, True, True]
```

Here None is delete-min. Only insertions have entries in the answer.
Run `python3 -B shy/test_shy.py` from the repository root for exact
reference checks, including compression and contraction tested separately,
short raw traces, ties, extreme ranks and multi-level recursion.

[Shy.lean](../LinearMatroid/Shy.lean) proves the exact block count
identity, scaled phase inequality and preservation of a final membership
gap between strict and weak thresholds. [ShySize.lean](../LinearMatroid/ShySize.lean)
proves the packet counts, lift bound, combined shrinkage and recursive
size sum. These proofs use a threshold-and-count model. The translation
from labelled queue operations, the dual and contraction implementation,
and the Python code are covered by written proofs and tests, outside the
Lean verification.
