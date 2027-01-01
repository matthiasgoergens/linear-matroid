# Pay for hidden splits by counting public continuations

[The first batch](FIRST_BATCH.md) needs the general rate only at the number of reports requested.

[Scanning the difference](CHANGE_SCAN.md) recovers all membership changes without either basis, paying only for swaps that fail to cancel.

[Changing the packet basis](PACKET_DATES.md) can encode Ω(n log₂ H) bits in the splits alone on simple graphs. A joint code pays only for the mask changes beyond linear cost.

[Terminal dates](TERMINAL_DATES.md) isolate the depth cost in terminal
components and show the tree count is sharp even on simple graphs.

[Aggregating wins across the public tree](GROUP_FUTURE.md) gives
deterministic prediction in O(m H log₂(2HM)) comparisons for m keys of
multiplicity at most M, H = 1 + log* m. This reduces the denominator
in the sufficient batch-gain condition to H log₂(2H) for H = 1 + log* n.

[Charging average visits](PACKED_FUTURE.md) gives exact expected
O(n H log₂(2H)) comparisons for H = 1 + packing depth. The predictor
can use the maximum average number of active visits over legal trees.

**Theorem (written proof).** Put H = 1 + log* n with binary logs.
On every n-element matroid a deterministic algorithm predicts a basis
missing at most n/96 members of the minimum basis in

    O(n H log₂(2H))

weight comparisons. An always correct algorithm finds the minimum
basis in the same expected comparison bound on every input. Break
ties publicly. Unweighted searches can be exponential. This saves
a factor of order log H over [FLOOD](FLOOD.md). The linear-comparison
question remains open.

[Forest lists](../prices/FOREST_LISTS.md#2-encode-all-levels-together)
describe a whole hierarchy cheaply on one graph. The optimiser
changes graphs. Its public split may disagree with the hidden split
even about the reference basis. So a forest for the initial optimum
need not describe the next call.

Instead **count** all possible continuation trees on each matroid.
A split leaving many continuations gets a large share of the forecast
mass. The public algorithm favours splits leaving **few** continuations
when the error costs are similar. Thus either the hidden split is
cheap to describe or the public split reduces the remaining budget.
We use a common graph only to count trees.

## 1. The unweighted menu

At size m above a large fixed cutoff put L = ceil(log₂ m), a = L³.
A split consists of ordered disjoint closed blocks, one marked trigger
in each, and the remaining labels. A slice is the restriction to its
block after contracting preceding blocks. The remainder is a final
slice. Require the following.

* At most m/(a+1) blocks close. Each has more than a labels and
  a connected slice. Deleting its trigger preserves rank and leaves
  components of size at most a.
* The final slice has components of size at most a.

The children are all these nonempty components after trigger deletion
and the final components, in canonical traversal order. A tree chooses
a split and independently a tree on each child. At or below the
cutoff there is one tree. No basis choices, covers, transcripts or
orders of final components are counted.

A split always exists. At the local minimum basis G orient feasible
exchanges from winners to outsiders. Start with isolated winners.
Insert outsiders cheapest first with edges to remaining winners.
When the resulting component exceeds a labels remove it as a closed
block, marking that outsider as trigger. Every crossing points
forward since an earlier outsider would have taken any remaining
neighbour with it. Every closed winner precedes its trigger and
every crossing from that block ends strictly after the trigger.
The [projection identity](SEAL.md#1-describe-the-hidden-partition)
gives the required slice and component tests. Call this the hidden
split.

For **every legal tree**, lift arbitrary leaf bases by union, omitting
triggers. Deletion preserves rank and the union of slice bases
saturates every block prefix, so this gives a basis. At the lifted
basis all exchanges go weakly forward, since an entering exchange
would overfill a prefix. Within a block the graph is exactly the
fundamental graph of the slice. Projecting by contracting the external
basis elements gives the same matroid as contracting earlier blocks
and restricting. Indeed earlier basis elements span the earlier
blocks, and later basis elements add full rank even over the whole
prefix through this block. Deleting a nonbasis trigger just removes
its vertex. Hence every descendant graph is induced from **one**
root graph. This argument requires no common weight order.

## 2. Count without paying for every level

Let C(M) count the trees. Put c = ceil(log₂(16H)). We claim

    P(M) = floor(log₂ C(M)) ≤ 16 c n.

Choose the cutoff so L at least halves on descent between nonleaves
and two size reductions give size at most log₂ m. Depth including
leaves is at most 4H and nonleaf volume V ≤ 4Hn. Summing on label
paths gives 8∑ m/L² ≤ n and ∑ m/L³ ≤ n/65536 by increasing the
cutoff. These estimates use only the visited sizes. They also bound
headers and trigger counts of one *different* split at each visit.

Here is an injective description of a whole tree.

1. Send the lifted root basis in n bits.
2. Work bottom up. At leaves return a spanning forest. Within each
   closed block extend the child forests to a spanning tree including
   the trigger. Do the same in each terminal component. Return their
   union. It is acyclic and no edge is ever discarded.
3. At each label send its final degree in unary with a terminator.
   For each incident edge send the depth at which it was added in
   c bits. There are fewer than 2n endpoint occurrences for n > 0.
   No pairing is sent.
4. At each nonleaf send the ordered trigger IDs using local indices
   with a count. This takes at most 8m/L² bits including the count.

Decode top down. At depth j retain occurrences of depth at least j
on this node's labels. These are precisely its returned degrees.
Find any acyclic realisation in the induced graph. At each true
prefix the winner degree sum minus the outsider degree sum is zero
in the original forest, hence also in this one. Every crossing
would contribute positively, so none occurs. There are no exchanges
between final components. The edge count forces a spanning tree in
every block and terminal component. Thus the decoder recovers the
unordered parts. The trigger list identifies closed blocks and their
order. The children are now determined. This proves unique decoding,
using [the forest lemma](../../LinearMatroid/ForestLists.lean).
Padding to the claimed bound gives the count. Return directly for n=0.

## 3. A price for each possible next split

For split S on M define

    u(S) = ∑_{child N of S} P(N),       d(S) = P(M) − u(S).

The exact recurrence C(M) = ∑_S ∏_{child N of S} C(N) gives
d(S) ≥ 0. Use mass 2^(−1−d(S)) for S. The masses sum to at most
one because ∑ 2^u(S) ≤ C(M) < 2^(P(M)+1). All counts are unweighted
integers. Unused mass may offer blanks.

Keep one weighted population across the public traversal. Each record
carries a proposed basis mask as in [shared prices](../prices/SHARED_PRICES.md#2-a-single-population-of-records).
Use uniform root masks. On descent restrict to the child, branching
independently on each surviving bit flipping at rate p = 2^(−c).
Keep all updates across siblings and retain pending masks. At each
call branch by the split masses above. Offer blanks for a mask that
is not a basis respecting the split and omitting the triggers. The
actual mask and hidden split always qualify. The split prices are
independent of the mask.

## 4. A single deterministic pass

Use [the inherited chain](PORTAL_FLOOD.md#3-get-stamps-without-sampling)
with b = 131072 c. Start with an empty sorted chain. At descent
restrict it to the child. At each node each record places cuts
immediately after its ordered triggers. Give the gap of each cut
in the inherited chain using L+1 bits per cut. Gaps count chain
labels at or before the trigger. Each closed winner forecasts its
own cut. Each outsider forecasts the last cut among strictly earlier
neighbouring blocks, blank if none. Other forecasts are blank.
On every true crossing x → y,

    x ≤ cut(x) ≤ cut(y) < y.

These are statements about the true order. The algorithm sees all
proposals and learns only by comparisons.

* Process each nonchain label once. Sweep the gaps, marking a gap
  whenever forecast mass accumulated since the previous mark exceeds
  2^(−b−c) times total mass, resetting there. Ignore blanks. Binary
  search among marks for the actual gap, inserting on a hit. On a
  miss give 2^b extra copies to records forecasting a gap in the same
  unmarked run. A missed insertion with forecast gap equal to actual
  gap earns at least b bits of log mass. Otherwise an omitted label
  with a forecast is separated from its cut by a chain label.
* On insertion branch each record on how the cuts in the gap divide.
  Their order is known. Encode the smaller count and a side bit with
  [the online split code](../prices/ONLINE_MERGE.md#the-coding-lemma).
  Telescoping gap potentials gives at most six bits per insertion
  plus twice the total cuts. Across all calls there are at most n
  insertions.
* For each omitted label search once more on the final chain.
  A winner forecasts comparison to the last chain member at or
  before its cut, an outsider to the first after it. Use blanks for
  missing neighbours. Run b+c [weighted median probes](../prices/CHAIN_PROBE.md#the-row-lemma),
  adding 2^b extra copies to surviving forecasts. In either search
  total mass grows by at most 1+p per row.

Count a true label as exceptional at this call if its forecast gap
agreed on an insertion miss or the second comparison was unresolved.
Count the union once, totalling R over calls. For a nonexceptional
crossing endpoint in the chain use its own position. For an omitted
one, separation ensures the forecast neighbour exists on the correct
side and the second search certifies the comparison. The chain thus
certifies every crossing with neither endpoint exceptional. The
searches cost O(mc) comparisons.

## 5. Choose the public split

For each legal S consider every basis respecting its prefixes and
omitting its triggers. Cover the crossing exchanges at that basis
not certified in the correct direction by the transcript. Let e(S)
be the minimum cover size over these choices plus the trigger count.
A full cover is always allowed. Choose a public split U minimising

    u(U) + 65536 c e(U).

Predict its triggers lose and recurse on its children. Sort at the
cutoff. This changes the objective of the [cover search](SEAL.md#4-choose-a-partition-we-can-actually-use).
By [improving cuts](../exchanges/IMPROVING_CUTS.md) the union of
the true child optima misses at most e(U) winners of the parent.
Each trigger deletion costs at most one additional miss, included
in e(U). The ranks agree, so patching true masks costs at most
2e(U) flips. Over the traversal write F = ∑ e(U). Final misses
are at most F and true flips J ≤ 2F.

At the same node the hidden S satisfies e(S) ≤ i+s for i exceptional
labels and s hidden triggers. Write A = 65536 c. By public choice,

    d(S) + A e(U) ≤ d(U) + A (i+s).

This is the key inequality. The public and hidden splits need not
agree on any child. Only the public drops telescope. With X the sum
of hidden drops and T the total hidden triggers,

    X + A F ≤ P(root) + A (R+T).                            (1)

## 6. Compare the witness with the population

Follow the history giving the true masks, splits, initial cut gaps
and subsequent gap divisions. It gains at least bR bits. Its splits
cost X plus one bit per nonleaf. There are at most 2n nonleaves,
since each unary node removes a trigger and there are at most n
leaves. The initial mask costs n, initial gaps at most n and online
divisions at most 6n+2T. Flips cost cJ. Unchanged bits and population
growth cost at most 6pV ≤ 2n using −log₂(1−p) ≤ 2p and log₂(1+p) ≤ 2p.
Thus

    bR ≤ 32n + X + cJ.                                     (2)

Combining (1)–(2) with J ≤ 2F gives

    (b−A) R + (A−2c) F ≤ 32n + P(root) + A T.

Since P(root) ≤ 16cn and 65536 T ≤ n, this gives 96F ≤ n.
Nonleaf comparisons cost O(cV) and leaf sorting O(n) for the fixed
cutoff. The output is a basis by Section 1. Apply
[fresh prediction and repair](../repair/PREDICT.md) on every minor,
reversing the strict order for dual calls. The bound per label is
nondecreasing and expected recursive volume is geometric. This
proves the stated exact comparison bound.

## Verification boundary

[FutureTrees.lean](../../LinearMatroid/FutureTrees.lean) verifies the
integer code capacity and nonnegative drops, telescoping with different
public and hidden children, and the final error bound.
[ForestLists.lean](../../LinearMatroid/ForestLists.lean) checks the
single-node recovery from filtered endpoint occurrences. The full tree
encoding, population algorithm and recursive matroid argument are
written proofs. We make no claim of priority.

[Small-instance check](../../scripts/check_future_trees.py) uses
reduced caps to exercise several levels. On all 512 binary [I₃ | A]
presentations and four eight-label cases, 17,781 tree/basis codes
for 17,697 trees decoded correctly. The check enumerates the splits
from contracted ranks independently of the forest decoder.

[Forecast deadlines](../lower-bounds/FORECAST_DEADLINES.md) show that
the simultaneous row task can itself require nH log H comparisons
at this description budget, even with one signed request per label
per plan. Exploiting the structure of valid splits remains possible.

[Face components](../exchanges/FACE_COMPONENTS.md#a-relaxation-of-the-public-split-search)
allow the reference to vary across compatible orders while retaining
a common set of forced labels. This can reduce the cover charge
from linear to zero.

[Promotion dates](PROMOTION_DATES.md) show that the mask changes
alone can require Θ(n log₂ H) bits even for one public legal tree
on a simple binary matroid. This does not force the algorithm to
choose that tree.
