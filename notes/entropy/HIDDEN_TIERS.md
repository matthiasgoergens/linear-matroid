# Pay the general comparison rate only for hidden difficult labels

Draw an order from independent keys. Let an adversary see the whole
order, move any h labels to arbitrary positions, and give the result
to a matroid optimiser. The optimiser gets no hint about who moved.
For every matroid the expected comparison bound is

    O(n + E[h] L(n)),    L(s) = ceil(H log₂²(2H)), H = 1 + log* s.

In particular **n/L(n) adversarial moves still allow linear expected
comparisons**. The [previous charge](ANCHOR_INFORMATION.md#adversarially-moving-labels)
was logarithmic per move. The same new bound holds for keys with
bounded sharing. The adversary may even choose how many labels to
move as a function of the input.

This follows from two more general results below. They apply to
arbitrary finite matroids. All trees use individual comparisons,
with public tie breaks and free unweighted work. A tree designed
for a prior is correct on every order, including orders of probability
zero. The unrestricted linear bound remains open.

## Two sparse samples with deletions

For any prior on the true order Π draw two uniform disjoint t-subsets
A,B independently of Π as a pair, with 1 ≤ t ≤ n/2. Set d = ceil(n/t).
After seeing the order and both samples, erase labels arbitrarily.
Let e be the total erased count and U,V the surviving lists in
induced order. Then the expected comparison cost is

    O(n L(d) + d E[e] L(n) + I(U ; V | A,B)).                    (1)

All constants are absolute. Only the distribution is used to design
the algorithm. It sees neither sample. Thus the
[erasure obstruction](TOWER_REPLAY.md) has a direct algorithmic
counterpart for every prior. If the two surviving orders are given
by proposals with prefix error at most u, add O(t log₂(2+u)) by
the displacement code there. Indeed the entropy of each true list
given its proposal is at most the correction cost.

## Hidden stream rates

Use the [stream model](STREAM_REPLAY.md). Conditional on hidden Z=z
there is a partition into streams. Each stream i has a reference
law Qᵢ for its suborder realised using independent sources, each
read by at most rᵢ keys. Stream orders can be arbitrarily dependent.
Let Dᵢ be their respective conditional divergences from Qᵢ in bits.
Choose aᵢ > 0 summing to at most 1/4 at each z. Give each label x
in stream i the integer threshold dₓ = ceil(rᵢ/aᵢ²). One may also
leave arbitrary labels outside the streams with dₓ = n+1.

**The thresholds may be hidden, even correlated with the order.**
The bound is

    O(E Σₓ L(min(dₓ,n+1)) + I(Π ; Z) + E Σᵢ aᵢ Dᵢ).             (2)

This removes the public upper bounds on the thresholds in the
earlier theorem. For example, the stream sizes and even which
stream is largest can be hidden. Number them by decreasing size
at each z and use aᵢ = 1/(4i(i+1)).

**Moving labels.** Take Z to be the set of moved labels. Its entropy
is at most n bits. Use one stream of unmoved labels with a = 1/4.
For each fixed mask use the restriction of the original law as
reference. By data processing the mean divergence is at most the
mutual information of the original order and Z, hence at most n.
This proves the opening claim. More generally a clean law P differing
from the reference Q adds at most KL(P || Q) inside the big O, by
the chain rule before restricting.

There is even one randomised solver for a fixed reference Q and
matroid, simultaneously for every edit rule. Write c(π) for its
mean comparisons on order π and h(σ,π) for the fewest labels whose
removal makes the orders agree. For bounded sharing and a constant C,

    E_{σ~Q} max_π [c(π) − C h(σ,π) L(n)] ≤ C n.

Indeed use finite minimax with the adversary choosing a map from
original to edited orders and the algorithm choosing an everywhere
correct tree. A mixture of maps is exactly an allowed random edit.
Repeated pair tests can be suppressed, making the tree set finite.
Maximising separately for each σ gives the display.

## Why the recursive samples get smaller

The [row reduction](../certificates/ROW_BLOCKS.md) can put a label
in two children. An unknown exceptional set could be charged many
times. At depth j count only successful splits, starting at zero.
Use a reciprocal sample rate and report budget

    r = 64(j+1)²,        m = K(j+1)²

for a large absolute integer K. An unsuccessful visit retries the
same minor at the same depth, retaining all observations. A successful
visit has expected total child size at most 63s/64 for s current
labels. Both children have depth j+1. Each particular label has
expected multiplicity at most 1+1/r among these children, **conditional
on the whole input** and the history before fresh sampling.

Consequently quadratic precision costs only linear total volume on
successful visits, and any label occurs at most twice
in expectation on any stopping line (a collection meeting each
root-to-leaf path at most once, decided at each node from its history).
The two budgets are

    (j+1)² + (63/64)·128(j+257)² ≤ 128(j+256)²,
    (1+1/r)(1+1/(j+2)) ≤ 1+1/(j+1).

Multiply the first by current size, the second by the indicator of
the label, and telescope. Retries transfer the budgets unchanged.
For the second bound condition also on any hidden input data
independent of the algorithm tape given the order. A child reached
after solving a sibling can be counted at its true eventual label
set, even when that solve is interrupted. Omitting children only
decreases either budget.

## Choosing the cap without knowing the labels

For (1), take d₀ = 4d. Mark x expensive if, given Π, the chance
that x is erased on either side exceeds 1/(8d₀). Set dₓ = n+1
there and dₓ = d₀ elsewhere, clipping to n+1. The expected expensive
count is at most 8d₀ E e. Every d₀-set of unmarked labels fixed
given Π and the independent tape has a surviving hit on each side
with probability at least 1−exp(−4)−1/8 > 3/4. This uses a union
bound on actual erasures, with no independence assumption on edits.
For (2) use the specified clipped thresholds.

At a visit run the [posterior gap experiment](GROUP_REPLAY.md#one-visit)
with m bits of surprise per nonpivot, costing at most m+5 comparisons
per label. Run the [expiry probes](../prices/EXPIRY.md) at accuracy
1/(128r) and [chain sandwich](CHAIN_SANDWICH.md) with at most s/64
exceptions. Use the resulting public history to choose a tier i.
Start at tier zero or the inherited tier, whichever is larger.
Take the first such i for which, with D the largest integer at most
n+1 satisfying L(D) ≤ 2^i, the posterior expected number of current
labels with dₓ > D is at most s/64. Skip tiers with no such D.
Call these labels bad for this visit. The algorithm uses the joint
prior for this test, never the actual thresholds. Children and
retries inherit i.

Local solves on components of size ≤ 64D cost O(s·2^i) by the
[general bound](../general/FLOOD.md). We pay this only at successful
visits. To see why the total is affordable, for every k ≥ 1 stop
each path when its chosen tier first reaches or passes k. At such
entries the expected number with L(dₓ) > 2^(k−1) exceeds s/64
conditional on entry history, by the failed test at k−1. The
per-label budget bounds expected total entry size by

    128 E #{x : L(dₓ) > 2^(k−1)}.

Below these entries, successful visits have expected total size
at most 64 times entry size by geometric contraction. Tier zero
uses the root directly. Sum with weights 2^k and interchange sums.
The expected local bill is O(W) for W = E Σₓ L(dₓ). This argument
charges the **first** move into a higher tier even when retries
know more than their predecessors.

## When to split

If q ≥ s/32 pivots, fix the chain decisions and recurse on the
residual. This removes at least s/64 labels. Otherwise maximise
w − rh by the [row search](../certificates/ROW_BLOCKS.md) on both
polarities with component cap 64D. Here w rows are retained and h
columns suspended. If the maximum is at least s/16, solve locally,
restore the h columns, recursively solve a fresh 1/r sample of the
reversed dual core, filter and recurse on the original residual.
The expected child sum is at most

    (w+h)/r + s − (w+h) + rh ≤ 31s/32.

The sample is the only extra copy of any label. The residual uses
the true sample answer, which is unique given the order and fresh
draw. This verifies both budgets.

Otherwise retry. Let M count labels in hidden expiry groups of size
at most 64D. The true basis in the better polarity witnesses score
at least M/2 − r·s/(128r) by dropping exceptional rows and suspending
exceptional columns. Thus M ≤ 9s/64. In each larger group reserve the
last D nonbad labels in true local order, or all if fewer. This uses
at most s/64 labels. Earlier nonbad nonpivots in these groups are
eligible. In expectation conditional on the post-probe history,

    eligible ≥ s − s/32 − 9s/64 − s/64 − s/64 = 51s/64.

The retry decision is public at this history. For (1), whenever
eligible labels exist D ≥ d₀ and the reserved suffix hits each view
with probability at least 3/4. The entire group and nonbad labels
are determined given Π and tape. For (2) assign each eligible group
to a stream with at least 2/pᵢ reserved members, pᵢ = aᵢ/rᵢ.
Such a stream exists since otherwise the D members would number at
most Σᵢ 2Daᵢ ≤ D/2, summing over represented streams. Sample the
stream once at rate pᵢ independently across labels, for the entire
run. Its hit probability is also at least 3/4. In either case the
latest sampled member of the group replays all eligible reports on
a hit, by the [common slot argument](GROUP_REPLAY.md). A bad member
later than the hit works just as well.

## Pay for retries once

Stop before starting a visit that would bring cumulative unweighted
volume above n ceil(log₂(2n)), completing by sorting the original
input. The fallback cost in expectation is at most a constant times
expected visited volume since at most n would be added at a visit.
On interruption omit remaining children as in [group replay](GROUP_REPLAY.md).
The finite cap permits telescoping without a termination assumption.

Let u,v be expected sums of ms over retries and successful visits
respectively. The depth budget gives v = O(Kn). Include the independent
algorithm tape as conditioning throughout. Non-gap comparisons,
headers, merge codes and constant bits per report cost in expectation

    overhead ≤ C((u+v)/K + W)

for an absolute C independent of K. Indeed expiry costs O(rs),
filtering and chain decisions cost O(s) in expectation, and local
solves have already been charged. The pivot threshold and posterior
surprise give at least 31u/32 bits of entropy for the pre-fallback
transcript. This lower bound sums realised surprises on retries.
It never conditions the gap probabilities on retrying.

For (1) use the two views (A,B,U) and (A,B,V), whose mutual
information is at most the term
in (1) plus 2n. Given either view send the ordinary transcript with
the [group headers and merges](GROUP_REPLAY.md), sending successes
literally. A hit saves m bits per eligible report, at least 153/256
of retry volume in expectation. Thus the two conditional entropies
sum to at most 206u/256 + 2v + O(overhead).
By the chain rule

    31u/32 ≤ 206u/256 + 2v + O(overhead+n) + I(U ; V | masks).

For (2) insert the shared headers from [stream replay](STREAM_REPLAY.md)
before the gap replies. Include a retry bit, the eligibility mask
and the owner of each eligible group. An owner can be named by the
local index of a member in that group given Z. The headers can use
the true order and Z but never the sampling coins. Let H be the
augmented entropy conditional on Z and tape. Then

    31u/32 ≤ H + I(Π ; Z),
    H ≤ 103u/256 + v + O(overhead) + H/4 + E Σᵢ aᵢ Dᵢ.

Indeed, in the entropy chain rule condition each eligible report on
its owner's view. The total reduction is at most the sum of the
individual view informations about the augmented transcript, bounded
by H/4 plus the divergence term by independent source projection.
The private hit flags and merge words cost O(s) summed over owners
in expectation at each visit by the binary word estimate in stream
replay. They allow all assigned hits to be decoded. This reasoning
uses a common transcript even when the tier changes.

In either case fix K large enough to absorb the u/K term. The total
expected comparisons including fallback are O(u+v+W). Fix a tape
of at most mean cost. As the input space is finite we may require
correctness and termination on every order when fixing the tape.

[HiddenTiers.lean](../../LinearMatroid/HiddenTiers.lean) checks the
two depth budget inequalities, the row contraction, eligibility
arithmetic and both scalar entropy absorptions. It also proves the
stopping bound for any finite sequence of rational expected loads
satisfying the branching recurrence. The derivation of those loads
from the recursion, the information inequalities and the algorithm
are written proofs. The unweighted search can be very expensive.
