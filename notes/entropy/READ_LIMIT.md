# Bounded sharing alone gives linear expected comparisons

[Group replay](GROUP_REPLAY.md) bounds the cost by O(n H log²(2H)) for H = 1 + log* k, with an absolute constant.

[Thinning a hidden view](THIN_VIEW.md) allows arbitrary interleavings
of dependent streams with separate bounded-sharing models.

[A change of law](READ_DIVERGENCE.md) costs only additive
relative entropy, even for a single solver serving all target laws.

**Theorem (written proof).** Let n almost surely distinct keys be
arbitrary functions of independent random inputs. Each input can feed at most k keys,
and each key may read any number of inputs. For every matroid there
is a deterministic comparison tree correct on every strict order
with expected O_k(n) comparisons under this law. The tree may depend
on the law. All structural and probabilistic computation is free.

This removes the pairwise density hypothesis of [shared inputs](READ_KEYS.md)
for a given law. Even copies of the same continuous variable with
different offsets are allowed. The earlier hidden mixture theorem
still has its stated hypotheses. The bound is distributional.

Assume almost surely strict orders. We may make all marginals
atomless. At the countable union of their atoms insert disjoint
intervals by adding a summable family of positive jumps to the
real line. Randomise within each interval by private noise. This
preserves the order almost surely.

We need just the following inequality for nonnegative functions of
single keys or pairs, with each key occurring at most twice. Put
r=2k. Then

    E ∏ f_j ≤ ∏ (E f_j^r)^(1/r).                              (1)

This follows by [successive Hölder inequalities](READ_KEYS.md#1-which-events-suffice)
over the independent inputs. Thus any numeric realisation satisfying
(1) for a fixed integer r ≥ 2 suffices, with constant depending on r.

## 1. How many partners can predict a key?

At scale m divisible by 16, partition key i's marginal into 2^(m/4)
consecutive equiprobable bins. Write V for its bin. Flag (i,j),
j distinct from i, when

    Pr[V=v | key j] ≥ 2^(−m/8)      at the realised v=V.

These are events under the original law, for analysis only. Write
w_ij for their probabilities. For sufficiently large m,

    Σ_j w_ij ≤ 8r,
    Pr[at least 8r realised flags from i] ≤ 2·2^(−m/4).        (2)

Indeed fix v. Let N count partners whose conditional probability
for this bin reaches the cutoff. Write σ=E N. Bayes gives
E[N | V=v] ≥ 2^(m/8) σ. By (1) on the indicators I_j forming N,

    E 2^(m N/(16r)) ≤ ∏ (E 2^(m I_j/16))^(1/r)
                    ≤ exp(2^(m/16) σ/r).

Conditional Jensen bounds the left side below by

    2^(−m/4) 2^(m E[N | V=v]/(16r)).

Comparing logarithms using the Bayes lower bound gives
σ ≤ 8r 2^(−m/8) for large m. Hence the moment is at most two.
Markov and a union bound over bins prove the tail in (2).
The Jensen inequality now gives E[N | V=v] ≤ 4r+16r/m.
Average over v for the first claim. The tail will let us discard
exceptional labels even after earlier stages bias the active set.

## 2. Several graphs, one survivor set

Use the [fresh-chain pilot algorithm](READ_KEYS.md#2-pilot-and-frozen-searches)
for the single given law. In particular m doubles from a sufficiently
large multiple m₁ of 16, d=2^(−m), s labels are active, and there
are ceil(γs+nd) pilots. The analysis rounds anchor positions by
the overlaid quantile grid of spacing d²/8 per marginal, much finer
than the bins in section 1.

Fix a large integer R and J ≥ 128r. Choose J positive constants β
with disjoint bands [β,Rβ) and Rβ ≤ 1/32 by geometric spacing.
At **every** stage try all J graphs on the same frozen searches.
Graph β requests i → j whenever

    w_ij > 2^(−βm).

Outdegree is at most 8r 2^(βm). Learn all requested comparisons by
[graph learning](STAR_ENTROPY.md) in O(s(1+log r+βm)) expected
comparisons on every order. Indeed the indegrees in the actual
orientation determine it and have at most binom(s+edge count,s)
possible vectors.

Compute both completions and the local decisions below for each
graph. Make **every** decision certified by any graph. All tests
are sound, so there is no conflict. Retain only these combined
fates and the pilot history for future designs, as in READ_KEYS.
In particular the sequence of active sets does not depend on
which β is later chosen for analysis.

### Asymmetric requests

Apply [propagation](SPARSE_PROJECTIONS.md#2-use-the-graph-only-where-it-is-affordable)
using every requested comparison regardless of requester. In the
left completion propagate the largest raw lower slot along paths
from cheaper to dearer. Record one incoming pointer or self at each
vertex. Group vertices inheriting one source. Sort groups of size
at most K by true comparisons, using topological order in larger
groups. At a point source place followers infinitesimally after it.
Reverse for the right completion. The slots remain in their raw
brackets by predecessor inclusion.

For each orientation let N_i consist of i and just the labels it
requested. Include in C_i all of N_i and all members of groups of
size at most K whose source belongs to N_i. Then |C_i| ≤ (K+1)|N_i|.
Every true predecessor of i in C_i is earlier in the left completion.
For direct neighbours use their comparison. For an extra member,
its source is no later in reality, so the source slot propagates
to i or is dominated there. In case of equality the small group
was sorted. The reverse assertion holds in the right completion.

As in [the local tests](GRAPH_ANCHORS.md#3-the-local-test-needs-only-a-one-sided-guarantee),
freeze the predecessors of i within C_i in that completion and vary
the outside cutoff between i's slots. The left test at the late
cutoff certifies wins, the right at the early cutoff certifies
losses. The number left undecided by this graph equals the sum of
the two charges (bit changes on moving the cutoff), by cancellation
of completion ranks. Points pay zero. Each charged i has an outside
threshold y whose completion position is between its slots. Write
j for the propagated source of y. Either its group is large or
**i did not request j** and j differs from i.

## 3. Pick one graph for analysis

Write A=Σ ms. For each graph discard charges at crowded heavy hits
or excessive light hits as in READ_KEYS. Their expected weight,
counting m per charge, is O_γ(n) by the pilot estimates. Also
discard charges from i with at least 8r realised flags at this
scale. These cost O(n) in expectation even summed over the original
labels at every stage, by (2).

For a small source group discard a charge if (i,j) is flagged and

    2^(−Rβm) < w_ij ≤ 2^(−βm).

Over all graphs, at each active i surviving the flag cutoff,
fewer than 8r flags can occur, each belonging to at most one band.
Each graph charges i at most twice. Hence one **fixed** β has
expected discarded weight of this last kind ≤ 16r E A/J.
The algorithm never needs to know this β.

For that graph let W be the total remaining charge weight. The
actual survivors are a subset of those left by this graph. By
doubling and the discard bounds,

    E A ≤ O_{m₁,γ}(n) + 2 E W + (32r/J) E A
        ≤ O_{m₁,γ}(n) + 2 E W + E A/4.                        (3)

Keep just the last remaining charge per target (breaking ties)
and the heavier orientation overall. This saves V ≥ W/8 weight.

## 4. Compress the selected arrows

Fix the tape. Use the [common message](READ_KEYS.md#3-the-common-message)
for the selected graph, replacing the threshold code with the
[local scan code](SPARSE_PROJECTIONS.md#3-recover-the-right-endpoint-to-test-against).
Send the fates from the union of all tests, all pilot reports,
sorted frozen anchor bin indices and selection flags. For the
chosen orientation send pointers, small group orders, point flags
and the completion basis. The pointers cost O(s(1+log r+βm))
bits even with large indegrees, by concavity and the outdegree sum.

Send the completion predecessor sets inside C_i by encoding the
orientation of all those requests in the completion. For each i
compute the two scans outside C_i contracting its frozen predecessors,
then also contracting i in the second scan. Encode both tables by
their additions and removals relative to the common basis. Their
count vectors determine the answers by strict optimality with
common weights. The total count is O(Σ |C_i|) by the
[deletion-contraction interface](BLOCK_ANCHORS.md#2-an-interface-of-at-most-b-outside-labels),
so both these codes cost O(s(1+log K+log r+βm)) bits by stars
and bars. The scan difference identifies y for each charge.
Send the frozen report of each large group source, at cost at
most (m+3)s/K.

The expected length before the optional reports below is at most

    O(n) + [Cβ + O(γ + 1/K + (1+log K+log r)/m₁)] E A,        (4)

for an absolute C. We describe only one graph. No later pilot
needs the other graphs' private traces.

For each selected i a supplied frozen report of j specifies the
elementary gap of y, or the anchor itself. A nonpoint's raw slot
uses the first or last gap of its group. A promoted point uses
its heavy singleton gap. For a frozen anchor source use the anchor
for y=j and the immediately following gap for a left follower
(preceding for a right follower). At most one raw bracket of i can
contain the threshold. The rounded bracket gives a fixed single-key
test of probability ≤ √d as in READ_KEYS. Reject impossible or
overly large rounded brackets.

For an unsupplied small-group source use its key to reconstruct
its report from the anchor bins, allowing automatic success on
boundary bin collisions of probability at most d. The forced
rounded bracket meets at most two of i's equiprobable bins from
section 1 up to null sets. Thus the probability of passing **and
not being flagged** is at most 2·2^(−m/8) plus the collision
allowance, by conditioning on j's key. For flagged pairs still
selected, the flag itself has probability ≤ 2^(−Rβm), since
the request graph and intermediate discard exclude larger
probabilities. More precisely, take the union of the nonflagged
test and the flag event only when w_ij ≤ 2^(−Rβm). This fixed
two-key event has probability at most 2^(−Rβm/2) for large m₁.
All tests bound the probability of a particular message under
the original law. We never condition on sending the message.

## 5. Popular sources and the final accounting

Among unsupplied arrows let H be the sum over distinct sources j
of their maximum incoming weight, directing the charge from i to j.
If H ≥ V/(64r), use one such arrow per source. Each key occurs in
at most two events. By (1) the negative log probability of this
message is at least Rβ H/(2r) ≥ Rβ V/(128r²).

Otherwise send j's report at each requested stage once per j.
By doubling the extra length is at most 4H. Now all events are
single-key tests. By (1) their combined surprisal is at least
V/(2r). After subtracting extra length this still gives at least
Rβ V/(128r²). The branch and report positions are determined by
the common message.

A prefix code's expected length bounds its entropy above. Thus

    Rβ E W/(1024r²) ≤ the common expected length in (4).

Choose R ≥ 16384(C+1)r² and fix the bands. Choose K large,
γ small and m₁ large so that the O term in brackets in (4) is
at most the **smallest** β. These constants depend only on r.
We get E W ≤ E A/16 + O_r(n). Equation (3) proves E A = O_r(n).
The comparison bill including all graphs, pilots, small sorts
and final sort is O_r(n) in expectation. Fresh graph algorithms
can be conditioned on each actual request and order. There are
finitely many strict orders, so fix a tape of at most the mean
cost terminating correctly on all of them.

## Verification scope

[Lean](../../LinearMatroid/ReadLimit.lean) checks the normalised moment
arithmetic, disjoint bands, the two coding alternatives and final
absorption, building on [propagation](../../LinearMatroid/GraphAnchor.lean)
and [scan coding](../../LinearMatroid/ScanTotals.lean). The probabilistic
proof and full algorithm remain written arguments.
[Directed tests](../../scripts/check_read_graph.py) exercise asymmetric requests,
popular sources, unequal brackets and both local charge identities
on binary and Vámos instances.
