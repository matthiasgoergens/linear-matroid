# Contract a batch of slots without rebuilding the rank table

In [interval scheduling with priced slots](RANGE_RELEASE.md) there are
n numbered slots and at most n jobs. Each job needs one slot in its
inclusive window [l,r]. Assume the input is feasible. A basis of M is
the set of occupied slots of any complete assignment.

Given any set C of slots, construct interval jobs for M/C on the
remaining slots. The following sweep takes O(n log(n+1)) total time,
O(n) space and **zero price comparisons**. In particular C need not
be independent. The [common endpoint case](#linear-total-work-when-affected-jobs-share-the-last-contracted-slot)
takes linear work. The unrestricted case remains open here.

### Example

Take windows [1,3] and [2,5], and contract slot 3. We could have used
it for either job. The one residual job can use any of 1,2,4,5.
Simply committing to the job with the earliest deadline loses options.
The sweep emits [1,5], then removes position 3 from the slot order.

## Algorithm

Start with a zero array s indexed by slot. Bucket jobs by left
endpoint. Visit l from right to left.

1. If l belongs to C, add one to every entry from l onwards.
2. For each job [l,r] in its bucket, find the first z ≥ r with
   s[z] = 0. Use a sentinel past the last slot if none exists.
   Subtract one throughout [r,z). If z is real, output [l,z].

Finally erase C from each output window using prefix counts of
surviving slots. No output window becomes empty. The code in
[scripts/interval_contract.py](../../scripts/interval_contract.py) uses lazy range addition
and minima on a segment tree. To find z, skip positive subtrees
and descend to the first zero in the remaining suffix. Only the
boundary paths and their siblings need inspection. All counters
and indices fit in O(log(n+1)) bits.

## Why a single stopping point works

For the proof only, consider the matroid on processed jobs given by
matchability into C. Let R(t) be the rank of processed jobs ending
by t. Maintain, for t ≥ l,

    s[t] = |C ∩ [l,t]| − R(t).

Moving l left accounts for the first update. For the second, take
a greedy basis B in increasing right endpoint order of the old
processed jobs, with arbitrary tie breaking. For each t, B restricted
to ends at most t is a basis B_t of those jobs.

When we insert [l,r], R(t) cannot change for t < r. For t ≥ r it
increases precisely when B_t can be matched together with the new job.
By Hall, matchability means the number of windows contained in each
interval is at most its count of C slots. This criterion suffices
even with holes in C, by splitting a union of windows into interval
components before intersecting with C.

Only intervals containing [l,r] can fail the new test. Trim any such
interval to [l,u] with r ≤ u ≤ t, dropping no relevant jobs and
possibly losing capacity. Since every processed job starts at or
after l, precisely R(u) members of B_t are contained there. So the
test passes iff s[u] is positive throughout [r,t]. This proves the
update and nonnegativity. The sweep never constructs B or B_t.

## Why the output describes exactly the minor

For any original interval I, let J(I) be its contained jobs. The
number of **uncompressed** outputs contained in I is exactly

    |J(I)| − rank of J(I) into C.

Indeed inspect the sweep just after processing the left end of I,
at the right end t. Each new job counted by t increased either
R(t) or the number of outputs ending by t, exclusively. Later
outputs start too far left to matter.

For any set S of surviving slots, the original jobs fit in C ∪ S
iff the output jobs fit in S.

* Forward, among J(I) at most their matching rank can use C. The
  remainder use S inside I, proving the output Hall tests for every I.
* Backward, the output count is at least |J(I)| − |C ∩ I|. Hall for
  the output therefore implies Hall for the original jobs in C ∪ S.

Use this equivalence before compressing. Taking all surviving slots
as S proves feasibility, hence no output disappears in compression.
The inclusion-minimal S on the original side are exactly bases of
M/C, since r_{M/C}(S) = r_M(C ∪ S) − r_M(C). On the output side
they are exactly the occupied sets of full assignments.

## Linear total work when affected jobs share the last contracted slot

Assume C is nonempty. Every window meeting C must contain max C.
The windows can cross and nest arbitrarily, and C may have holes.
Reflection gives the same result for min C. For instance all windows
can straddle noon while we contract an arbitrary set of morning slots
including noon. Windows missing C entirely are also allowed.

**Algorithm.** Emit unaffected jobs unchanged before compression.
Sweep left endpoints downwards. Start with an empty maximum queue of
capacity zero. At a contracted slot increase capacity by one before
processing the local jobs. For each affected job [l,r], insert r.
If this overflows the queue, extract its maximum z and emit [l,z].
Compress all output windows as before.

**Proof.** An unaffected job already has zero slack at its deadline
since there is no contracted slot in its window. It changes nothing.
For t at least max C, the slack equals the current queue capacity
minus the number of queue keys at most t. Initially both are zero.
A contracted slot increases the capacity. Every affected deadline r
lies in this suffix. With spare capacity there is no zero from r
onward, so inserting r implements the full suffix decrement. With
a full queue the first zero from r is the larger of r and the old
maximum (use r alone for an empty queue). That is exactly the
extracted key z. Inserting r and extracting z decrements slack on
[r,z) and nowhere else, proving the invariant.

**Offline queue.** The extraction times depend only on capacity and
size. Number them chronologically. For each insertion record the
number of extractions already performed. Visit insertions by decreasing
deadline using buckets. Give each the earliest unused extraction after
its insertion, appending dummy extractions at the end to drain the
queue. This is correct by induction on decreasing priority with fixed
tie breaks. All earlier eligible extractions have gone to larger keys,
and at the first free one the key is available and beats every
remaining competitor. Discard the dummy answers.

[contract_common_end](../../scripts/interval_contract.py) uses one slot per insertion
including the dummy tail. It calls [assign](../../scripts/slot_cross.py) with a
common exclusive right endpoint so it processes the supplied order.
Successor with deletion takes linear total work. Keep bitmaps of
Θ(log n) bits with a first-set-bit lookup table of size O(√n).
An empty block joins the run pointing to its next nonempty block or
sentinel. Maintain explicit run owners, rewriting the smaller side
on each union. Each of O(n/log n) blocks changes owner O(log n)
times. All other operations take constant time on a word RAM.
Overall this uses O(n) work and space and zero price comparisons.

[Lean](../../LinearMatroid/IntervalContract.lean) checks the local full-queue
stopping and prefix-count identities. The offline assignment and
running time are paper arguments. The checker also compares output
multisets with the general sweep on 1,000 larger random instances
satisfying the hypothesis.

## What still costs time

The remaining data structure question is narrow. Starting from zeros,
allow one suffix increment per index in descending index order, with
arbitrarily many intervening operations starting at r ≥ the current
index. Each must return the first zero from r and decrement until
just before it. All requests are known offline. A linear total bound
would remove this logarithm. It would still leave the price queue,
extension queries and exact repair to implement efficiently.

[Lean](../../LinearMatroid/IntervalContract.lean) checks the reduction of
the Hall tests to one row, the first zero test, emission arithmetic
and both local counting implications. The matching interpretation
and implementation proof above are on paper. Running
`python3 -B scripts/check_interval_contract.py` compares every basis with
direct matching enumeration on every feasible window multiset and
contraction through four slots, then on 3,000 larger random inputs.
