# Set aside the inversions

**Theorem.** Suppose the comparison transcript gives a partial order P,
and we have a partition into antichains called packets. On the union
of packets of sizes in [2^i,2^(i+1)) assume width at most q 2^(i+1),
for fixed q ≥ 1. Let G be the minimum basis in the actual strict order.
Let e be its Hamming distance from the nearest vector F of cheap prefixes,
one prefix per packet. Set L = max(2,ceil(log₂(n+1))).

A single such preparation gives exact Las Vegas optimisation in

    O(n + e L²)

expected additional comparisons on each input. In particular **e of
order n/log² n suffices for linear cost**. No prefix, length, exception
location or error budget is supplied. No condition on minors is needed.
As in [chain pivots](../boundaries/CHAIN_PIVOTS.md), unweighted work is free.

This removes the triple logarithm from [tapered voting](../boundaries/TAPER.md) and
tolerates more errors. It also gives a prediction with expected Hamming
error at most 4e. The open question is how to get useful packets on
arbitrary matroids.

## The idea

When a sampled loser precedes a sampled winner in a packet, something
has gone wrong with the prefix model. Keep that neighbourhood in the
minor until the end, but stop guessing there. This costs comparisons.
In exchange, every wrong bit in that neighbourhood leaves the population
that can mislead future guesses. We can balance these gains against
fresh mistakes exactly, even for a very sparse set of wrong bits.

## Algorithm

Call a live label active until it is frozen. Frozen labels are still live.
Retired winners are contracted and retired losers deleted. Initially all
labels are active. Fix a chain partition for each layer meeting its width
bound. Let b = 1+ceil(log₂ q). Visit multiples j of b in decreasing order
from the largest at most the highest layer index down to zero.

For j > 0 use U = 2^j and p = 1/U. In layers i ≥ j take two independent
samples of chains, each chain included independently with probability p.
Use every active label on a selected chain. The first sample gives
**delimiters**, the second **probes**. The union gives pivots. A pivot
can have both roles. Each packet meets a chain at most once, so within
that packet both are independent Bernoulli samples of labels. We need
no independence between packets.

Merge pivots and locate them against every live label by the
[asymmetric merges](../boundaries/NOISY_PIVOTS.md#why-the-comparison-cost-is-linear-for-fixed-parameters),
including a merge with the sorted frozen list. A pivot's exact greedy
bit Y in the current minor follows from rank on its full live cheaper
set. The two samples use the same pre-update minor.

In each participating packet the delimiters cut the active order into
gaps [a,b) between consecutive delimiters. Ignore the ends. Pair
successive gaps disjointly, starting at the first or second gap with
equal probability. Ignore incomplete pairs and pairs with either
length greater than 3U. In a remaining pair write X for the left gap
and Z for the right. Count losing probes in X and winning probes in Z.

* If both counts are positive, freeze the pair.
* If only the second count is positive and it is at least two, toss
  a fair coin. On heads retire X as winners.
* Symmetrically, with at least two losing probes in X and no winning
  probe in Z, retire Z as losers with probability one half.

Always retire every pivot at its exact current bit, overriding any
other action. Perform the updates simultaneously. Sort newly frozen
labels and merge them into the frozen list. At j = 0 merge all remaining
active chains and the frozen list and finish the current minor exactly.
The retired bits give a prediction. Apply [exact repair](../repair/REPAIR.md)
with fresh randomness to get G.

## One pair pays for itself

Condition on the stage history, delimiter coins and pairing, leaving
the independent probes fresh. A bit is dirty if Y disagrees with F.
F remains a prefix on the active subsequence. Call an agreement changed
away from F a fresh mistake. Let V count fresh mistakes. Let A count
dirty labels leaving the active set by freezing or by retirement at Y.

Suppose X contains a clean loser. Then F is zero throughout Z, so every
winner in Z is dirty. Let x count clean losers in X and d count winners
in Z. Only guessing X can cause fresh mistakes in this pair. Write
h(t) for the probability of at least one hit in t Bernoulli trials and
g(t) for at least two. Then

    2 E[V] ≤ x (1−h(x)) g(d),      E[A] ≥ d h(x) h(d).

Indeed guessing requires missing all x and seeing at least two of d,
followed by heads. Seeing at least one of each freezes the pair, with
any dirty pivot there retiring at Y instead. Delimiter overrides only
improve the bounds.

Two elementary inequalities suffice,

    p x (1−h(x)) ≤ h(x),          g(d) ≤ p d h(d).

For the first, count exactly one hit. For the second, after the first
hit there are at most d fresh trials left. Multiplication gives
**2 E[V] ≤ E[A]**, including when d = 0. If Z contains a clean winner,
reverse and complement. These cases are disjoint, and otherwise there
are no fresh mistakes. Sum over pairs and then average the delimiters.

## No amplification

Let D count dirty **active** labels. Let H count disagreements with F
in the full provisional vector of retired guesses and live greedy bits,
including frozen ones. If C dirty labels are retired with a changed bit,
at most C+V remaining bits change by
[minor sensitivity](../boundaries/NOISY_PIVOTS.md#why-early-mistakes-cannot-cascade-unchecked).
Thus

    D' ≤ D − A + V,       H' ≤ H + 2V.

Changes on already frozen labels count towards H and never re-enter D.
It follows that H+2D is nonincreasing in conditional expectation. It
starts at 3e, so the triangle inequality gives expected prediction error
at most 4e. Also E[D] ≤ e at every stage by the first inequality alone.

## Comparison cost

**Frozen list.** An inversion requires some dirty probe, and each pair
has size at most 6U. Thus the expected number newly frozen conditional
on the history is at most 6U p D = 6D. In expectation O(eL) labels ever
freeze. Sorting new batches costs O(eL²) in expectation, as does scanning
the whole frozen list once per stage. The pivot side of these merges is
charged below.

**Progress.** For the proof only, split the active order of a participating
packet into chunks of 5U, with a short tail. Discard from the estimate
the tail, the possible chunk straddling F and chunks containing more
than U/4 dirty bits. These total at most 10U + 20d labels for d dirty
bits in the packet.

In any remaining chunk divide the positions into five consecutive groups
of U. With absolute positive probability the delimiter counts are
1,0,1,0,1 respectively, since U ≥ 2 and p = 1/U. With probability one
half the two resulting gaps are paired. Each has length between U and
3U. If F is one throughout, the right gap has at least 3U/4 winners.
There is constant probability of two winning probes there (split these
winners into two groups of size at least U/4) and independently of no
losing probe in the left gap, since (1−1/U)^(3U) ≥ 1/64. With probability
one half the entire left gap then retires, including exact pivots.
For F zero reflect the two gap roles. The counted gaps are disjoint.
Consequently for some fixed ρ < 1 the expected next active size of a
packet of active size m is at most

    ρ m + O(U + d).

**Summing ages.** On the t-th participation starting at t = 0 a packet
of original size s has age h = i−j in [bt,b(t+1)), so U ≤ s 2^(−bt).
Iterate the recurrence. The initial size and U terms give O(s) even
after weighting each visit by 1+h, by convolution of two geometric
sequences with finite first moments. A dirty contribution at any visit
costs O(L) over all subsequent visits by geometric decay and h ≤ L.
Summed across packets and stages this gives O(n + eL²) expected weighted
active size.

The [chain merge bound](../boundaries/NOISY_PIVOTS.md#why-the-comparison-cost-is-linear-for-fixed-parameters) uses precisely
this weighted size for fixed q, including merges against narrower layers
before their first participation. More explicitly, each chain enters
the union independently with probability 2p−p² ≤ 2p. The expected
pivot count multiplied by U is at most twice the participating size.
Conditioned on a sampled chain, the expected number of sampled chains
in layer i is at most 1+4q 2^h. Both changes affect only constants in
the cited ordering and locating estimates. The final full merge obeys
the same bound at p = 1. Finally exact repair costs O(n + eL(1+log L)²)
in expectation, within the stated bound.

## Verification scope

[Lean](../../LinearMatroid/PacketFreeze.lean) proves the two hit inequalities
by counting die strings, their combination for the pair and the local
potential update. The algorithm, sampling interpretation and global
comparison analysis above are written proofs.

The [implementation](../../scripts/freeze_pivots.py) returns the prediction.
[Checks](../../scripts/check_freeze.py) enumerate probe outcomes and coin flips for
all binary words of lengths two through six, all pair splits and
reference prefixes at p = 1/2 and 1/5. They also check every pivot's
cheaper set, the live minor and reference repair on random examples.
These checks use the true order for auditing, outside the predictor.
