# Deterministic compression with arbitrary packets

**Result.** Within each bin, group arrivals arbitrarily into packets of
sixteen. Keep the twelfth-smallest key in each packet. Every representative
that survives certifies five survivors. The two recursive problems together
have size at most 63n/64 with the block sizes below. No quantile partition,
randomness or selection on unbounded inputs is needed.

This is an alternative proof of the [offline result](README.md).
The original algorithm already has a better proven shrink factor. The
point here is how little order information suffices. See also the
[bin normal form](BINS.md) and [other approaches](PARTITION.md).

## Where the two sides of an order statistic go

Give each insertion a distinct key by breaking ties once by original index.
A bin inserts all its arrivals and then deletes k minima. A packet stays
within one bin. Take the a-th smallest of b items, using one-based ranks.

* If the representative is cheap (at most a threshold t), at least a
  arrivals are cheap. This pays for deletions in the smaller instance.
* If the representative survives, it will certify itself and the b−a
  larger items in the packet. This pays for the recursive call.

These two counts overlap in exactly the representative. As with
median of medians, local comparisons give two rank certificates. Here
we recurse on a heap problem and need no global pivot.

## Compress the entire sequence

Start a counter e at zero. For each bin in order, ignore its incomplete
packet **only in the sample**. Insert one representative per full packet
into the small heap. Then perform the following update.

    pops, e = divmod(e + k, a)
    repeat pops times: delete-min if nonempty

A small bin can delete more than it inserts. The excess can hit earlier
representatives. Never cap pops by the number of new representatives.
Ignore a pop that finds the heap empty, consuming it immediately.
The small trace is an ordinary raw shy-heap problem. Convert it to its
canonical word before recursion, preserving final identities. All arguments
about intermediate states below refer to the raw trace.

## Proof by threshold counts

Fix t. Let q and p count cheap items in the full and small heaps.
At every bin boundary maintain

    a p ≤ q + e,       0 ≤ e < a.

Suppose c arrivals and s representatives in the bin are cheap. Disjointness
gives a s ≤ c. Write k+e = a j + e' with 0 ≤ e' < a. Then

    q' = max(0, q+c−k)
    p' = max(0, p+s−j)
    a(p+s−j) ≤ q+c−k+e'.

Truncating preserves a p' ≤ q' + e'. In particular p' positive implies
q' positive, even with the counter. This last implication is why a
remainder of a−1 is safe.

For example a=12 and eleven deletions leave the representative untouched
and e=11. There may be only one cheap key left in the full heap.
The next deletion costs the small heap a whole pop, even if the new bin
produced no representative.

Take t equal to a surviving representative. It witnesses p positive from
its bin end onwards. If t or any heavier item of that bin were ever
deleted, that bin's deletion phase or a later one would end with q=0.
All arrivals precede all pops within the phase, and keys are distinct.
This contradicts the invariant. Thus at least b−a+1 items can be marked
per winning packet. The implementation marks exactly those packet members.
It is also safe to extend through the entire bin.

## Choosing the parameters

Let m count full packets, d count original deletions, and z count surviving
representatives. The counter charges exactly floor(d/a) pops in total.
Some may be unsuccessful, so

    z ≥ m − floor(d/a).

Dual orientation gives d ≤ n/2. Ignoring leftovers for a moment, n=b m.
We need more certified items than representatives, since the two recursive
lengths are m and n minus the certificate count. A sufficient condition is

    (b−a+1)(1−b/(2a)) > 1.

| Packet size b | Rank a | Certified per win | Guaranteed certificates per packet at half rank, ignoring leftovers |
|---:|---:|---:|---:|
| 4 | 3 | 2 | 2/3 |
| 8 | 6 | 3 | 1 |
| 9 | 7 | 3 | 15/14 |
| 16 | 12 | 5 | 5/3 |

The smallest feasible b for this inequality is 9. Indeed put u=b−a.
The condition is (u+1)(a−u)>2a, equivalently
(u−1)a > u(u+1). For u=0,1 it fails. For u=2 it needs a≥7,
for u=3 it needs a≥7, and for u≥4 it needs a>u.

The failure for thirds of four is real for this rule. Use one bin with
packets (1,2,3,4), (5,6,7,8), (9,10,11,12) and six pops.
The sample inserts 3,7,11 and pops twice. Even lifting across the bin
certifies only 11 and 12. The two sizes sum to 3+10=13 on twelve inputs.
With more packets, cross-packet lifting can help. To keep the same
ratio for 3j packets, assign the lowest 8j keys to 2j losing packets,
then give each winning packet two of the next 2j keys and two of the
top 2j keys. Only the top 2j are certified. This example concerns the compression rule, not a lower bound
for algorithms on one bin, where ordinary selection suffices.

## Arbitrary traces and actual shrinkage

Orient the canonical word so at least half its bits grow. Use the
[exact block identity](README.md#2-exact-action-of-a-block-on-an-unknown-incoming-collection)
on consecutive blocks of 512 arrivals. Simulate each from empty using a
bounded exact heap. If D and F denote local deletions and survivors,
respectively, regroup as in the bin note.

    D_1 | F_1 D_2 | ... | F_(last−1) D_last | F_last

Each bin deletes the size of its D part. This comparison step controls
the number of bins. No sorting across packets is required. If few bins
are given already, use those directly. The zero-comparison normalisation
alone could leave every bin smaller than sixteen.

For n>512 we have h ≤ ceil(n/512)+1 ≤ 3n/512 bins. At most 15 items
per bin are omitted from the sample. With b=16 and a=12,

    16m ≥ n−15h
    5z−m ≥ 4m−5d/12 ≥ n/24−15h/4 ≥ n/64.

Contract in the original oriented word, including every uncertified
leftover in the residual problem. Solve the residual, restore the marks
and undo orientation. The two recursive lengths sum to at most 63n/64.
Strong induction gives exactness. All work outside recursion is linear
per level of input volume, so worst-case work and comparisons are O(n).
The bound is deliberately conservative.

## Verification and scope

A [second proof in Lean](../FORMAL.md) goes from disjoint packets to
an explicit comparison-tree bound on arbitrary destructive meld trees.
It uses the two orientations in [the laminar note](../notes/heaps/LAMINAR.md).
Its low-rank side uses auxiliary minima and its high-rank side rounds
each batch separately. The implementation below uses the carry variant.

[packets.py](packets.py) implements this variant on canonical inputs,
sharing tie-breaking, local simulation and contraction with shy.py.
Run `python3 -B shy/test_packets.py` from the repository root.
[ShyPackets.lean](../LinearMatroid/ShyPackets.lean) proves the counter
invariant, positivity transfer, total mass inequality and size bound.
The disjoint packet counts and translation between item identities and
thresholds are mathematical arguments here. The Python code is tested
separately. No priority claim is intended.

## Questions to pursue

* [Sparse rank queries](SPARSE.md) remove exact local evaluation. Can
  packets cross bin boundaries without any local rank queries either?
  An early deletion can remove a heavy witness before its lighter
  packet members arrive. A proof needs to protect those witnesses.
* Can one use both orientations to make thirds of four useful?
  The example only rules out the specific single-pass progress argument.
* Which other matroids admit disjoint local rank certificates combined
  with a global counter? The needed implication is persistence of a
  winning witness at every later boundary.
