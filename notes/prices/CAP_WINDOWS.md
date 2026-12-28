# Read the changes from either end

An offer in [record caps](RECORD_CAPS.md) can fall many times.
But if the desired prediction is near the **last** change, we can
activate the offer just in time. The decoder can learn the times
of future minima without learning their values. This removes the
finite-plane obstruction to the earlier scan.

## What this gives on arbitrary matroids

Fix a public order of processing the n labels, integers k,K ≥ 1
and 0 < ε ≤ 1. Use the [forecast chain](FORECAST_CHAIN.md) with
a new decoder. In

    O(n (k + log₂(K+2)) / ε)

deterministic comparisons one gets the following simultaneously
for every basis giving true exchange directions and **every subset
T of targets**, even one chosen after the comparisons. All
structural computations are free. For general menus of at most
2^C bipartite direction graphs add O(C/ε) comparisons.

Use two orientations. For an earlier winner and later loser use
ordinary ranks. For an earlier loser and later winner use reflected
ranks and reverse the arrows. In each orientation sources are
cheaper than targets. Processing time never changes. Work with
either orientation and any T of omitted targets in it. There is
an exceptional set of at most εn labels, allowed to depend on
the entry, orientation and T. An uncertified edge s → t with
source processed first and t in T, outside that set, must satisfy
one of the following.

* Both labels were omitted, and t's bracket is strictly inside
  s's at both ends with less than 1/K of its actual rank count.
* Both were omitted, and **at least k strict decreases occur
  before t and at least k after t** in the following sequence.
  Moreover t's bracket contains the original offer z(s).

Use the [grid](GROUP_FORECAST.md#what-the-earlier-report-supplies)
of at most K+2 points on the source's bracket. Its least point at
least the rank of s is z(s). Let [l(i),u(i)] be the integer ranks
inside the bracket of target i. Start at z(s) and scan the targets
in T adjacent to s, in processing order, including ones processed
before s. Replace the running cap by its minimum with u(i).
Only strict decreases count. Thus for the second alternative
there are adjacent targets with times

    i₁ < … < iₖ < t < j₁ < … < jₖ

and

    u(t) ≥ z(s) > u(i₁) > … > u(iₖ) > u(j₁) > … > u(jₖ).

Each displayed decrease beats **all** earlier adjacent upper
endpoints in T. This is stronger than the existence of a long
decreasing subsequence.

## Finding the end without seeing future reports

Consider one source, with the end of the sequence as exclusive
cutoff. The last decrease before the cutoff is the **first
occurrence of the minimum** among adjacent upper endpoints before
that cutoff, provided this minimum is below z(s). Otherwise there
is no decrease. After finding it, move the cutoff to its position
and repeat. This enumerates decreases backwards, including when
several endpoints tie.

Perform one round for all sources at once. The encoder sees the
whole run in hindsight. Send the mask of sources still having a
decrease, and for each target the number of times it was selected
as a minimum. The counts cost at most 2n bits in unary. The mask
costs at most n. The decoder knows the graph, T and every current
cutoff. It assigns each marked source to any eligible neighbour
with those multiplicities. Eligibility uses adjacency and time
only. The threshold test against z(s) is subsumed by the mask.

**Every feasible assignment is correct.** Give target i score
n u(i)+i with indices starting at zero. Any different assignment
strictly increases some scores without decreasing any. Their sum
is fixed by the counts. This proof uses the scores, while the
decoder uses none of them. In particular the cutoff of a source
can be recovered even before its original grid is available.

After k rounds the decoder has the kth last decrease for each
source, or knows there are fewer. At query t activate the source
if t is **strictly after** this cutoff, or if there were fewer.
This is equivalent to having fewer than k decreases at or after t.
At most k−1 decreases are active by this rule per source.

## Combining the two ends

Also activate a source if there have been fewer than k decreases
strictly before t. This test is available from past reports once
s has been processed, by replaying even those made before s.
The front rule pays for at most k decreases. Use the union of
these two rules.

For a high request with a visible active witness s, we know

    l(t) ≤ rank(s) ≤ cap(s) ≤ z(s) ≤ u(t).

Indeed every neighbouring upper endpoint is above rank(s).
List all distinct active adjacent caps of visible sources in
descending order. The encoder sends in unary the number above
u(t). Predict the first remaining value. It is at least the
witnessing cap, so it is in the bracket. Every rejection charges
a different active source dropping at this query. This gives
at most (2k−1)n rejections in total. The scan needs no indication
of which witness works.

For completeness, a mutual nonnested pair has a source grid
point in the later bracket. If a point below rank(s) works, use
the greatest low point of any visible neighbour. It too is in
the bracket since all low points are below the target rank.
Otherwise the least high point z(s) works, by mutuality. A high
witness with fewer than k drops on either side is active, since
a witness cannot drop at t itself. Send a mark for low, active
high or abstain at each target. Multiple witnesses only need
one prediction.

Include T, the graph, grid classifications, insertion ranks and
the reverse messages in the tape. The [causal code bound](FORECAST_CHAIN.md#from-messages-to-marks)
leaves at most εn/3 marked targets per tape with the indicated
comparison budget and a sufficiently large constant. All possible
masks and messages participate in the **same** preparation.
Malformed tapes can abstain.

Apply the [two final searches](FORECAST_CHAIN.md#applying-the-mechanism).
For the second search take precisely the nonnested edges into T
failing the second alternative above, excluding the marked targets.
The insertion tree, grid classifications, T and recorded brackets
determine these edges. None is mutual by the prediction argument.
The zero-pass mutual sweep and chain search therefore certify
every such direction except at another 2εn/3 labels. We need
neither the true graph nor the true masks as algorithmic input.

## A branching consequence of allowing arbitrary subsets

Suppose a matching of uncertified nonnested omitted pairs in one
orientation has more than d εn edges. Write s(t) for the earlier
source paired to t. Start with the matching's targets T₀. Apply
the result with this mask and remove pairs meeting its exception
set, leaving T₁. Repeat on T₁ and so on. Each round loses at most
εn pairs by disjointness, so T_d is nonempty. No new comparisons
are made and the remaining pairs need not be mutual.

Pick a root in T_d. For a node t in Tᵣ with r positive choose
a child on either side of t in time from its strict decreases
among Tᵣ₋₁ at s(t). Each side has at least k choices. With
k ≥ 2^(d+1) we can grow a full binary tree of depth d with all
targets distinct, avoiding previously chosen vertices greedily.
Each child is adjacent to the parent's matched source, and

    u(right) < u(left) < z(s(t)) ≤ u(t).

**Correction to the no-shortcut claim in the first version.**
A left child's record forbids a shortcut to an earlier, cheaper
descendant only if that descendant belongs to the mask used for
the child selection. At a node in Tᵣ the child is taken from Tᵣ₋₁
but the grandchild can be in Tᵣ₋₂ outside Tᵣ₋₁. Thus the tree
statement allows chords, even on a run of left steps.

For example take three matching targets at times 1,2,3 with upper
endpoints 1,2,3 and every edge present. With mask {2,3} the source
matched to 3 can see a first decrease at 2. With mask {1,2,3}
the source matched to 2 can see a first decrease at 1. Take the
original offers equal to the respective matched upper endpoints.
The source at 3 is adjacent to 1 as well. This tests the inference
from left records alone, not the full preparation theorem.

Consequently if these ordered trees are excluded at some fixed
depth, linear preparation suffices to leave only nested exchanges
outside a small vertex mask. Indeed a maximal matching covers the
offending edges by its endpoints. This is a necessary pattern for
large residual matchings, not a general solution. Both arbitrarily
deep patterns and surviving nested exchanges remain possible gaps.

## Checks

[CapWindows.lean](../../LinearMatroid/CapWindows.lean) proves the last
minimum characterisation, histogram uniqueness, existence and
exact activation criterion for the backward pass, the two charge
bounds, the rejection test and the two-sided count implication.
The composition with chain forecasting and the branching argument
are written proofs.

Run `python3 -B scripts/check_cap_windows.py`. The test recovers each
backward assignment by matching against copies of the histogram
without knowing the scores, then checks the scan and charges.
For the [finite-plane example](RECORD_CAPS.md#why-the-bill-can-still-be-large),
k=1 suffices. A line's private source had one earlier decrease
but has none left. The competing point sources are inactive at
their line queries since they drop there and already dropped at
preload. Only the 2q² preload rejections remain, compared with
2q²+q³ previously. This counts rejected values, not all bits.

[Fans and staircases](HALF_GRAPH.md) characterise paths that
really do lack forward shortcuts. Applying that characterisation
directly to the tree above would require an additional argument.

[Returns after cap decreases](CAP_RETURNS.md) skip arbitrarily long
runs of record lows and force alternating returns to the original offer.
