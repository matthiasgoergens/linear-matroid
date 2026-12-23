# Sparse ranks instead of exact block evaluation

**Result.** We can implement the recursive shy-heap algorithm without
computing either exact local set. We keep chronological blocks and the
mathematical identity for their effect. No local heap or full block sort
is used during compression. In particular this does not justify freely
mixing arrivals from different times into arbitrary packets.

For a warning example take R(16), G(1), ..., G(15). Moving the pop to
the end would keep 16 although it was actually popped immediately.
The rank-12 packet with one pop and no incoming carry would survive in
the compressed word and incorrectly certify 16 along with 12 through 15.

## A scalar query

Use the [canonical representation](README.md#1-canonical-word-reversal-and-contraction)
with G an insertion and R an insertion immediately followed by a pop.
Break ties by occurrence. Define D and F *mathematically* as local
deletions and survivors from an empty start. Their sizes d and f are the
numbers of R and G operations respectively. For any pivot t scan the
original block with two counters initially zero.

    for each arrival x:
        if x < t:
            c += 1
            q += 1
        if this is R: q = max(0, q - 1)

At the end q is the number of F elements below t and c−q is the
number of D elements below t. This is exact because a pop removes one
cheap key whenever possible. Run the weak threshold alongside the
strict one, using equality of occurrence labels for the pivot itself.

To find the j-th smallest of either side, compare j with the two
counts for that side. Go left if j is at most the strict count, right
if it exceeds the weak count, otherwise return t. Split a list of
requests between branches so each pivot is visited at most once.
Counts use the whole block, even when the candidate interval has
shrunk. The pivot can be any remaining candidate. Each recursive
descent eliminates it. Unrequested branches are never visited.

## Which ranks suffice?

After orienting to r ≥ n/2, split into blocks of at most 512 arrivals.
Use ascending ranks on each side. For a representative at rank j
request also the next three heavier ranks that exist on that side.

| Side | Representative ranks | Small operation |
|---|---|---|
| D | d, d−16, d−32, ... while positive | R |
| F | 16, 32, 48, ... through f | G |

Append D representatives then F representatives within each block.
Only representatives enter the smaller solve. Each carries a list of
at most four distinct labels including itself. Mark this list if its
representative wins. The lists are disjoint within each side because
their starts differ by at least sixteen. D and F are disjoint as well.
Unrequested items and all other unmarked labels stay in the residual.

The [block identity](README.md#2-exact-action-of-a-block-on-an-unknown-incoming-collection)
allows us to reason as if all D arrivals preceded their pops, followed
by all F arrivals. If there are a D items above a threshold and u F
items at most that threshold, the sample has ceil(a/16) and floor(u/16)
respectively. Hence at both intermediate and final phase boundaries
the full cheap count dominates sixteen times the small cheap count.
At the threshold of a winning representative the small count stays
positive from its own phase onward. Popping any of its listed labels
would empty the cheap prefix at the end of the deletion phase in
question. This gives the same contradiction as in the original proof.
Contract only certified labels in the original word and recurse.

## Cost

Let b = ceil(n/512), m be the number of representatives, z the number
of sample winners and c the number of certified labels. Summing the
rounding bounds gives

    16m ≤ n + 15b
    16z ≥ r − 15b
    c ≥ 4z − 6b.

Only the heaviest D representative and the last F representative in
each block can have a short list. Each costs at most three missing
labels. Thus m+n−c ≤ 7n/8 + (171/16)b ≤ 63n/64 when n>512,
using b ≤ n/256. Smaller inputs go directly to exact simulation.

At most B pivots each scan B items in a block of size B. This costs
O(B²), hence O(n) overall per pass for B ≤ 512. The geometric
recurrence proves deterministic worst-case linear work and comparisons.
This particular implementation trades speed for a simple proof about
which information the compression needs. It need not beat local heaps
in practice. It can also determine the full partition incidentally
on some inputs.

## A separation by indistinguishability

Take one full block of 512 arrivals in descending order. Give it
15 initial R operations, 496 G operations, then one final R.
Swap the final two weights, 2 and 1, in a second instance.

* D contains the first 15 occurrences and the smaller of the final pair.
  The only requested D rank is its maximum, 512.
* F has 496 elements. Its smallest requested rank is 16, with key 17.
  All its other requests have still larger keys.

With the implementation's middle-position pivot rule, the only active
interval containing either final key always contains both and at least
the 17 smallest keys. Otherwise it contains no requests and is skipped.
Neither final key becomes a pivot. Both compare identically to every
pivot. Consequently the two complete comparison transcripts, compressed
words and witness lists are identical. The exact local survivor masks
differ. Even unrestricted reasoning from the queried comparisons could
not recover the exact block partition in both cases. This separation
concerns the compression step. The residual solve must eventually tell
the two instances apart.

## Evidence and open question

[The implementation](sparse.py) and [tests](test_sparse.py) include the
two transcripts, exhaustive rank queries on five arrivals, mixed blocks,
ties and multilevel recursion. Run `python3 -B shy/test_sparse.py`.
[Lean](../LinearMatroid/Sparse.lean) checks the scalar counts against
the exact reference heap, pivot hits, rounding, separation of windows
and the shrinkage arithmetic. The search, certificate assembly and
recursion for this variant are written proofs, separate from the
[full decision-tree proofs](../FORMAL.md).

A stronger question remains. Can we select temporal packets directly,
without even querying the ranks of the implicit local D and F sets?
