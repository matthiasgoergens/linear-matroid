# Discover small competing groups by contracting whole packets

The [random contraction test](RIVALS.md) asks when two elements become
parallel nonloops. Here is a reason to **merge the rivals and run the
test again**. A competition that was exponentially hard to observe
can become visible in a single query. We get an unconditional
approximation guarantee on every matroid.

For a partition P write K(P) for the maximum connectivity
λ(X) = r(X)+r(E−X)−r(E) over unions X of its parts. Let K_d be the
minimum over partitions of maximum part size d. As in [local cuts](../cuts/LOCAL_CUT.md),
K measures the worst cost of ignoring interleavings. We used to search
over partitions with exponentially many rank calls.

**Theorem.** For 1 ≤ d ≤ n, without weight comparisons, find a partition
P into packets of size at most d with

    K(P) ≤ (16 d³ + 2) K_d.

The algorithm takes floor(log₂ d) rounds. Exact scores suffice, or
use O(nd⁶ log(2n/η)) rank queries with success probability at least
1−η. One rank query returns the rank of one specified set. The sampled
implementation uses polynomial total work given a rank oracle.

Sort within each output packet and concatenate in any order. Greedy
on this list misses at most 2 K(P) winners on **every** weight order,
simultaneously. Indeed the same [local cut prediction](../cuts/LOCAL_CUT.md)
is within K(P) of both optima, since their internal orders agree.
This comparison step costs O(n log₂(2d)) and a further n rank queries.
The sharper local cut prediction can also be used if rank queries
are free. For fixed d and sufficiently small K_d/n on each required
minor this supplies [fresh repair](../repair/PREDICT.md) with a linear-cost
predictor. Take e.g. η = 1/384 and (16d³+2)K_d ≤ n/384.
Failures still give rank-sized predictions. There is no universal
small-K_d hypothesis. Uniform half-rank matroids already violate it.

The gain here is finding the groups from sampled rank information.
With unlimited structural computation the exact minimum K_d was
already available. The proof below also works when no partition
is supplied even for analysis, using distance to a direct sum instead.

## What to score

For two different packets i,j independently include every other
packet in C with probability t, identifying packets with their label
sets. Use the interaction

    D(i,j | C) = r(C+i) + r(C+j) − r(C) − r(C+i+j),
    w(i,j) = 2 ∫₀¹ t(1−t) E D(i,j | C) dt.

Here + means union. After contracting C, D is the number of places
i loses if j goes first. On singletons D is precisely the parallelism
indicator. In the [rare interaction](LEAKAGE_RATE.md#the-rare-interaction)
take d copies of the sum of d binary unit vectors as one packet and the
unit vectors as the other. The individual external probability sum is
4d/binom(2d,d). With these packets D = 1 and w = 1/3.

For a useful interpretation let F(P) be mean connectivity of a random
packet union, first choosing t uniformly and then including packets
independently at rate t. Then

    w(i,j) = F(P) − F(P with i,j merged),
    Σ_{i<j} w(i,j) = F(P),        K(P)/3 ≤ F(P) ≤ K(P).

For the first identity couple the two inclusion bits to agree.
The mean rank decreases by t(1−t) E D. Integrating gives the same
loss for the complement. For the second let f(t) be expected rank.
Differentiating the multilinear expectation twice gives
−f″(t) = 2 Σ_{i<j} E D. Integrate against t(1−t) by parts twice.
The result is 2∫ f(t)dt − r(E). Finally take a maximising cut and
give its sides separate inclusion rates. Expected connectivity is
concave in each rate separately by submodularity. Interpolating from
the four corners bounds it below on the diagonal by 2t(1−t)K(P).
Two interacting packets attain the lower constant.

## One observation per row for all possible partners

Give each packet an independent uniform priority Uᵢ. Scan in increasing
order. Let Yᵢ be the number of winners in packet i, just the rank
increment on adding it. Then

    w(i,j) = 2 E Yᵢ ( [Uᵢ < Uⱼ] − (1−Uᵢ) ).

Condition on Uᵢ = t and the predecessor set excluding j. The two
placements of j give t(1−t) times the difference of the two increments
before multiplying by two. In a permutation of m packets replace Uᵢ
by position(i)/(m+1), its conditional expectation given the order.
Thus **one permutation and m rank queries give observations for every
pair**. Individual observations can be negative.

More importantly, suppose a second matroid N on the same labels has
greedy answer differing in at most h membership bits on every order.
At every packet partition, including ones mixing components of N,

    Σᵢ max_{j≠i} |w_M(i,j) − w_N(i,j)| ≤ 2h.                 (1)

Use the same permutation and arbitrary common internal orders.
Each row error is bounded by 2 E |Yᵢ(M) − Yᵢ(N)|. The sum of the
absolute count differences is at most h on each scan. Take the empty
maximum to be zero. No probabilistic assumption on real weights occurs.

## Every packet in a small connected component has a partner

Suppose a component of N is partitioned into p ≥ 2 pure packets,
none containing anything else. Ignore all other components.
For each packet i,

    max_{j≠i} w_N(i,j) ≥ 2/(p(p+1)).                           (2)

Expose the other p−1 packets in random order. As they arrive, the
marginal rank of i decreases by nonnegative amounts totalling its
connectivity, at least one by connectedness. In the sum of the row
scores each drop at step a is weighted by twice the mean of U(1−U)
for the a-th of p−1 uniform order statistics. Indeed condition on the
arrival time of the packet causing the drop in the integral defining w.
The permutation is independent of the sorted times. Integrating the
beta density gives 2a(p−a)/(p(p+1)) ≥ 2(p−1)/(p(p+1)).
Divide by p−1. Rank one on p singletons gives equality.

## Algorithm and error budget

Start with singleton packets and D = d. While D ≥ 2 do the following.

1. Set t = 1/(2D(D+1)). Estimate all scores with absolute error at
   most t. Draw an edge if either directed estimate is at least 2t.
2. Merge each connected component into one packet if it contains at
   most d original labels. Leave every packet of an oversized component
   unchanged. Replace D by floor(D/2).

For analysis let N have components of size at most d and satisfy (1)
via h differing bits as above. Mark a component damaged the first
round any of its packets has row error in (1) at least t. This tests
the **model** error, independently of the allowed estimation error.

Inductively an undamaged component is partitioned into at most D pure
packets. No edge can leave it, even towards damaged packets. The ideal
score is zero and the undamaged endpoint controls both estimates by
symmetry of the true scores. When there are at least two packets,
each has an ideal neighbour of weight at least 4t by (2), hence a
selected neighbour. Every resulting component fits, and the packet
count at least halves. A single packet stays alone. Thus on exit every
undamaged component is exactly one output packet.

At most 2h/t components are newly damaged per round since their
witnessing rows are distinct before the merges. Over the halving
sequence Σ D(D+1) ≤ 2d². Therefore **at most 8d²h components,
containing at most 8d³h labels**, can be damaged.

For every output packet union X, λ_N(X) ≤ 8d³h. To compare
connectivities, scan X first and then last. Each rank increment count
on X differs by at most h between M and N. Thus λ_M(X) ≤ 8d³h + 2h.
In fact the two errors together cost at most h. The difference between
the two X counts for X-first is bounded above by the number of M-only
winners, and that for X-last in the opposite direction by the number
of N-only winners. Their individual upper bounds are (h ± (r_M(E)−r_N(E)))/2,
which still sum to h.

To supply N take a minimising partition and a locally maximal cut of
its parts. Use the direct sum of the [local pool minors](../cuts/LOCAL_CUT.md#local-construction)
in the orientation where the combined pool fits the rank, dualising
back when necessary. Before padding the pool misses at most K_d
winners and its size is at most the rank, so it differs by at most
2K_d bits on every order. Complementing preserves that distance.
The minors are fixed independently of order. Components of N refine
the original parts. Substitute h = 2K_d to prove the theorem.

## Sampling and checks

With R = floor(log₂ d) rounds, use fresh independent permutations in
each round. For R > 0 take

    ceil(8 d² ln(2 n² R / η) / t²)

scans per round. Observations lie in [−2d,2d]. Hoeffding and a union
bound conditional on each current partition give the simultaneous
guarantee. The fourth powers of the halving scales sum to O(d⁴).
The simple [implementation](../../scripts/packet_rivals.py) explicitly updates all
pairs, so its time is larger than its rank query count.

[Tests](../../scripts/check_packet_rivals.py) compare exact contraction sums with
all permutations, check energy identities, bounds and single-rank truncations, and recover
small direct sums. [Lean](../../LinearMatroid/PacketRivals.lean) checks the
local covariance and merge identities, moment inequality, neighbour
averaging, edge thresholds and halving budget. The integration, coupling
and full recovery argument are written proofs.
