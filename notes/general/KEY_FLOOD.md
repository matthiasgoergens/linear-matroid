# Change the basis to save the message

[Aggregating wins across the public tree](GROUP_FUTURE.md) gives
deterministic prediction in O(m H log₂(2HM)) comparisons for m keys of
multiplicity at most M, H = 1 + log* m. This reduces the denominator
in the sufficient batch-gain condition to H log₂(2H) for H = 1 + log* n.

[Deterministic prediction for repeated keys](../cuts/GROUP_PORTAL.md)
uses O(m H log₂(2H) log₂(2HV/m)) comparisons for any fixed
fraction of errors on V occurrences of m keys, H = 1 + log* m.
The proof combines changing bases with packing splits.

[Drop counters](../batches/DROP_CODE.md) remove the multiplicity restriction
when marginal drop chains are short.

[Sampling whole blocks](../adaptive-tests/BLOCK_PILOT.md) permits private competition
and an arbitrary shared submodular cost. It gives linear comparisons
with bounded blocks and O(n/(H³ log₂⁸(2H))) shared bits, H = 1 + log* n.
The repeated-key solver also handles polynomially many copies in H
at the same comparison rate per key as for a single occurrence.

Write H = 1 + log* n and B = ⌈H log₂²(2H)⌉. Here is a weaker
**sufficient condition** for exact expected linear comparisons on
arbitrary matroids. On every minor of size n, in expected O(n)
comparisons, achieve

    E D = O(n/B),

where D is the largest gain from independently advancing elements
in [one batch](../packets/UNSORTED_ANCHORS.md). The old denominator was
H² log₂(2H). We do not know how to achieve this preparation in general.

The new ingredient is a prediction theorem. Give a matroid m ≤ n
groups of at most M occurrences each, M polynomial in 2H. Compare
group keys, breaking ties inside groups publicly. For every fixed
δ > 0 we can produce a basis with at most δMm wrong membership bits
in expectation, on every input, in expected O_δ(mB) comparisons.
Structural computations can be exponential.

The obstacle in adapting [FLOOD](FLOOD.md) is that a single uncertain
key can move M winners. Instead of tracking all the answers through
the recursion, **choose a different reference basis in each pass**.
Only the uncertain keys need to keep their true priorities. Every
other priority becomes public. The blocks survive, although exchanges
can appear that were absent at the true optimum.

## The fixed plan

In a call on u groups above a large constant cutoff, take L = ⌈log₂ u⌉
and a = L³. Work first in the analysis. At the true greedy basis draw
arcs from winning occurrences to losing occurrences for feasible
exchanges. Identify occurrences by group and omit loops. Insert groups
in true order, keeping the induced graph on inserted, unremoved groups.
Whenever a component exceeds a groups, close it and remove it. Call
the newly inserted group its trigger. Treat the remainder as one
terminal part. Its components have size at most a.

Every crossing goes from a closed block i to a later part, with head
strictly after trigger gᵢ in true order. Removing gᵢ from its block
leaves components of size at most a. The trigger may itself win copies.

Sample groups independently at rate 1/L and sort the anchors once,
in expected O(u) comparisons. Set

    r(x) = 2 (# anchors strictly before x) + [x is an anchor],
    sᵢ   = 2 (# anchors at or before gᵢ).

Maintain public bounds lo ≤ r ≤ hi from comparisons with anchors.
Anchor slots are exact, and nonanchor bounds are even. Permanently
mark all triggers and all closed x with r(x) ≥ sᵢ in their own block.
Their number t has expectation at most 2u/L². Indeed the latter
exceptions lie in the unsampled run ending at the fixed trigger,
of expected length at most L, and there are at most u/(a+1) triggers.

## Why the plan survives

At the start all groups are bad. A good group stays good. Relative
to the current reference basis require:

* Every closed good x has hi(x) < sᵢ for its own block.
* Crossings go forward in block order. For each crossing out of i,
  a good head y has lo(y) ≥ sᵢ and a bad head is truly after gᵢ.
* Each closed block is connected and the component size tests above
  hold. Permanently marked groups are bad.

Replace the reference by greedy in this order. Bad keys retain their
real slots and true order. Good keys take slot lo, **after** bad keys
at that slot, with public ties. Keep public occurrence ties everywhere.
The initial replacement does nothing.

Here is the proof for an arbitrary replacement. Process blocks in
order, contracting all earlier blocks. They are saturated by the old
basis because no exchange enters their union. Inductively they are
also saturated by the new one. Thus the two remaining bases live on
the same contraction, with their induced exchange graphs. For the
new basis this is greedy in the remaining order, since it admits
no improving internal exchange.

Fix the next block A. The new prefix through its trigger consists of
A and a disjoint set C. Indeed all good members precede the trigger
and bad members keep their order. A good key other than the trigger
precedes it exactly when lo < sᵢ. For an unsampled trigger this uses
the tie rule, and for a sampled trigger no other key can use its odd
slot. Hence **no old exchange goes from A into C**. There is also no
old exchange entering A from anywhere in the contraction.

Why does this suffice even though C might contain losers whose
winning neighbours are outside the prefix? Write f(X) for rank
minus the number of old winners in X, on occurrences. It is nonnegative
and submodular. We have f(A)=0. Enlarge C to D by adding all old
winners outside A. Every loser in C is spanned by those winners by
the fundamental circuit test. Thus f(D)=0 and D avoids A. Submodularity
on A∪C and D gives

    f(C) ≤ f(A∪C).

Changing basis adds a modular function to f. Consequently for the
new slack h we have h(A)+h(C) ≤ h(A∪C)=0, by greedy on the prefix.
Both sets are saturated, excluding exchanges in both directions.
This proves the induction and the new crossing condition. The good
upper bounds did not depend on the basis.

For clarity, the connectedness tests also survive. In the contraction
both bases on A are bases of its restriction. The components after
identifying groups are intrinsic: a partition of groups has no
exchange across it exactly when the two ranks sum to the total rank.
This follows by saturation on both sides. The same argument applies
after deleting the trigger group, since it was last within A in both
orders and the rest of A is saturated. The terminal contraction is
fixed too. This finishes the replacement proof.

## Describe only bad keys

At the beginning of each pass make this replacement in the analysis.
Let v be the current bad count. The following message is hypothetical.
The algorithm probes a weighted population of all messages.

1. Send the ordered triggers and dates sᵢ, the bad mask, and the
   **new win counts only at bad groups**. These determine the new
   basis. Assign integer primary prices to good groups in public
   order with gaps and initial space for u bad groups. Insert the
   unknown bad prices in those gaps in the hybrid order. Scale all
   primary costs to dominate the sum of public occurrence tie costs.
   On bases with the specified bad counts the unknown contribution
   is constant. Minimise the remaining public cost. Distinct individual
   weights ensure a unique greedy optimum.
2. In each closed block root a spanning tree at its trigger. Record
   only parent-to-child steps following an arc **into a bad child**.
   Send their head mask and tail counts. As in [the flood decoder](FLOOD.md#3-decode-a-block-starting-at-its-trigger),
   take the union of all arc sets with these degrees. No such set
   crosses blocks: the degree balance on every block prefix is zero
   and crossings point only out.
3. From each trigger in turn follow incoming arcs backwards among
   remaining groups, and outgoing arcs to good heads with lo < sᵢ
   or along the decoded union. No step escapes, and all rooted paths
   are available. Remove the recovered block. This works even when
   a group has both roles.

For each bad, nonpermanent group forecast two tests. If closed, ask
whether r < its own date. Ask whether r ≥ the largest date of a
crossing into the group, using zero if absent. Each is a single
anchor test or automatic. The decoder need not know permanent marks:
issue these forecasts for all bad keys, allowing false replies on
marked keys. Blanks and comparisons already known are free. Make
every unmarked bad key with both tests resolved good. The invariant
holds at the current basis and hence at the next replacement.

## Comparison and error accounts

Choose c = ⌈log₂(max(M+1, C H))⌉ for a large constant C depending
on δ, p = 2^(-c), b = 16c. Use fresh populations even between passes.
A fixed padded header costs O(u/L²) bits. Use Bernoulli p for both
masks, mass (1−p)p^j for each tail count j, and c bits per bad count.
The true record has negative binary log mass at most

    4cv + O(pu + u/L²).

Malformed records can give blanks. Use b+c weighted median probes on
each of the 2u rows. Multiply unresolved weights by 1+2^b, leaving
the others unchanged. The unresolved fraction before multiplication
is at most 2^(-b-c), so total mass grows by at most 1+p per row.
This is the [row lemma](../prices/CHAIN_PROBE.md#the-row-lemma). Hence the
number R of unresolved true rows and the next bad count satisfy

    16cR ≤ 4cv + O(pu + u/L²),      v' ≤ t + R.

After c passes at most O(t + pu + u/L²) groups are bad. Every crossing
between good endpoints is now certified by hi(x) < sᵢ ≤ lo(y).

As in [grouped closing](KEY_SEAL.md#1-close-components-on-keys),
enumerate bases and ordered partitions meeting the forward crossing,
trigger count and component size tests. Minimise the group cover of
uncertified crossings. The final reference witnesses the bound just
proved. Project each part at the chosen basis and force its trigger
to the chosen bits. The [improving cut bound](../exchanges/IMPROVING_CUTS.md)
charges at most M missed winners per covered group, and forcing
costs at most M per trigger. Recurse on the remaining components,
sorting at the cutoff. Misses add by the triangle inequality and
wrong bits are twice misses.

Each descent reduces size to at most L³. Above a sufficiently large
cutoff, L at least halves, and two descents reduce size to at most
log₂ u. Thus total internal size is O(mH), and the sum of u/L² can
be made arbitrarily small compared with m by summing along each
group path. Conditional on entry, the plan precedes the fresh sample.
Consequently the expected total cover and trigger count is at most
δm/2 by increasing the cutoff and C. Each internal call takes expected
O(uc²) comparisons, proving the claim.

## Apply to sampled predecessors

In [the proxy argument](KEY_SEAL.md#6-consequence-for-arbitrary-matroid-preparation)
take M=B and sample k=⌊Kn/B⌋ anchors for a fixed large K. Split
each proxy key into consecutive groups of size at most B in public
tie order. There are at most k+1+n/B groups. Expected comparison cost
is linear, and choosing δ sufficiently small makes additional expected
errors an arbitrarily small fraction of n. The proxy itself misses
at most

    j E D + n exp(−k(j+1)/n)

winners in expectation. For E D ≤ A n/B take j=⌊ηB⌋ with η small
compared with 1/(1+A), then K sufficiently large compared with 1/η.
If B ≤ K use ordinary FLOOD directly at cost O(Kn). Thus the
[prediction reduction](../repair/PREDICT.md) applies. The missing step is still
preparation, even though its target has improved.

## Checks

[ClockRebase.lean](../../LinearMatroid/ClockRebase.lean) proves the slack
transfer from absence of old dependencies, the resulting separation,
the slot test and one pass of arithmetic. It constructs the tight
enlargement by dependency closure using [JointForest](../../LinearMatroid/JointForest.lean).
The existing [Flood](../../LinearMatroid/Flood.lean) decoder and
[KeySeal](../../LinearMatroid/KeySeal.lean) count lemma apply unchanged.
The complete algorithm and its expected bound are written proofs.
[The finite check](../../scripts/check_clock_rebase.py) exercises successive
replacements on binary examples, including changes of basis and
new crossings. It does not simulate the probe budget.
