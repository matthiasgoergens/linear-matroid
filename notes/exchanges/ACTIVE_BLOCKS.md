# Charge parallel screens to the number of simultaneous pivots

In [cached reciprocal pivots](ACTIVE_PIVOTS.md) drop the condition
on **every common label**. Assume only that the active graph induced
by changed labels has maximum degree two. So a common row can touch
arbitrarily many cheaper winning columns, and dually for common columns.
Inactive edges are unrestricted everywhere.

Use all reciprocal pairs in each round. Let rᵢ count them and let
k = Σ rᵢ be the initial number of changes per shore. These counts
do not depend on which certified common labels are removed. At a
changed vertex the ordinary nominee is changed, so removing common
labels does not change its choice. Projecting away the common labels
in the analysis commutes with the pivots.

**Two bounds.** The first algorithm takes expected

    O(n + Σ rᵢ²)

comparisons. Thus bounded simultaneous pivot count gives linear cost,
even over a linear number of rounds. The second algorithm, for any
fixed ε in (0,1], takes expected

    O_ε(n + k^(1−ε) (R D)^ε),    R = max rᵢ,

where D counts common labels with at least three active changed
neighbours in the original graph. Take zero extra cost if k = 0.
For ε not a reciprocal power of two the displayed bound uses the
next smaller such exponent and absorbs the difference in O(n) when
R D ≤ k. Interleaving takes the better bound. As usual verify and
fall back on failure. The degree promise is only for the cost bound.

## Changes to the cache

Recover active edges into certified changes by **three** extrema per
live label in the refresh. When a label has three active certified
neighbours, it must be common and can be retired immediately. For
the others the first two suffice. Include cached incidences in this
test. The same active rectangle proof maintains the degree bound
on changes. Moreover a common label gaining an active changed contact
loses one and gains at most one, even with arbitrarily many contacts
of its own. So a common label reaching three was counted in D.

Run the pairing step for unknowns in both orientations. The witnesses
have two certified cheaper columns each in their local orientation.
Across both orientations the keys together involve at most 4rᵢ labels,
since each key vertex was open or newly certified. Retire witnesses
with three active certified neighbours before screening the rest.
Use the following rules instead of assuming a projection succeeds.

## One round of either algorithm

For the first bound group by equal key, taking disjoint triples and
leaving at most two witnesses per key. Use a [lifted screen](PIVOT_CLAWS.md#lifting-the-screen-on-any-matroid)
per triple on its two endpoints. Success settles at least one witness.
Failure exposes a third cheaper winning column at one witness, which
also settles it. The leftovers number at most 2(4rᵢ)².

For the second bound run [small dense blocks](PIVOT_BLOCKS.md) on the
key multigraph instead, in each orientation. All block projections
cost expected linear comparisons in the live volume together, as
their vertices are live and counted at most twice per edge in total
when summed over the blocks. The full lifted queries can also use
**only live labels**. Indeed the only possible return besides the
rejected witness is a column touching a witness actively, by the
lifting proof. Every witness was unknown at the start of this round,
when a cached vertex had only certified active neighbours. Thus even
a dense full circuit can be restricted to live candidates before
running the shared extrema batch.

Let fᵢ count failed blocks this round. Each retires a distinct common
centre so Σ fᵢ ≤ D. Fix s a power of two, b = 3·5^(log₂ s).
In the block estimate use d = max(1,⌈fᵢ^(1/s)⌉) separately **in each
round** and replace the vertex bound by 4rᵢ. This is just analysis,
not input to the algorithm. The total number of witnesses in the
tails and earlier failed blocks this round is at most

    4(16+b)d rᵢ + b fᵢ.

The same bound works for both orientations together because they
use disjoint key vertices. Fix the structural choices by public
tie breaking, so the comparison randomness changes no counts.

## Account for waking labels

Let m be live volume and a its common part at entry. There are at
most 2rᵢ unknown changes after nominations. Apply the
[block round inequality](PIVOT_BLOCKS.md#choosing-the-scale-only-in-the-proof)
with 2rᵢ in place of the error count, since both the unpaired and
unknown changed counts are bounded by 2rᵢ. Let M count the skipped
witnesses above. For the first algorithm take b = 3 and M just the
leftovers. As m' ≤ a'+6rᵢ for the next round and a ≤ m,

    m + 2b m' ≤ 2b m + (16b+2)rᵢ + 2M.

Summation proves the first bound immediately. For the second,
concavity with weights rᵢ/k gives

    Σ rᵢ fᵢ^(1/s) ≤ k^(1−1/s) (Σ rᵢ fᵢ)^(1/s)
                  ≤ k^(1−1/s) (R D)^(1/s).

This proves the claimed bound with 1/s ≤ ε. One may keep the
sharper weighted sum when failures occur mainly in small rounds.

[ActiveBlocks.lean](../../LinearMatroid/ActiveBlocks.lean) checks the
key count, round inequality and triple leftovers. The changes to
the cache, comparison algorithm and concavity step are written proofs.
