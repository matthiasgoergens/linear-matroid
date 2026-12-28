# Partition the endpoints, leave the targets alone

**Update.** [A binary hierarchy](../trees/TREE_ESCAPE.md) shows why the
budget for extra comparisons can matter at every scale.

A sparse transcript can have many more reachable pairs than edges.
[Random deletion](CONE_DELETION.md) charges a label once for every
chain of proof endpoints reaching it. Here we can make most of those
charges disappear **without locating the targets in weight order**.

## One partition

Fix win claims of length at most d after a transcript P of O(n)
comparisons. Use strict order and minimise. Pick any set S of
endpoints. Partition just S in increasing order into K consecutive
nonempty bins, balanced to within one element. Learn the maximum
of every bin too. This costs O(|S| log(2K)) comparisons by repeated
median splits at prescribed ranks. Assume that cost is O(n).
Use K = 1 for empty S, with no work.

For the analysis assign every label to the first bin whose maximum
is at least that label, or to the last bin if none exists. Write
i(y) for this index. Use **original** reachability, including equality.
Define

    D(y) = |{z in S : z ≤ₚ y and i(z) = i(y)}|
           + |{other endpoints z : z ≤ₚ y}|.

**Theorem.** If ∑ D(y) = O(n), for any fixed ε > 0 we can miss at
most εn of the winners with a satisfied claim and return at most
εn losers, using expected O(n) comparisons. More generally it
suffices that at most εn/8 labels have D(y) above a fixed bound.
The estimate need only hold in expectation for expected error bounds.
The test can use all short proofs via [redirection](REDIRECT.md).
As in [cone deletion](CONE_DELETION.md), positive linear coverage
of winners on each required two-basis problem would suffice.

**Proof.** For a losing x, every claim with an S-endpoint in an
earlier bin is hit by the previous bin maximum. That maximum is
actually cheaper than x, and the new transcript puts every such
endpoint at or below it. No comparison with x is needed to include
it in an *existence proof* of a blocker.

Consider the other claims. Mark each endpoint independently with
probability q. An endpoint outside S deletes its original upset.
A marked z in S deletes only the portion of that upset in its own
bin. If z occurs in a remaining claim and z ≤ₚ y with y cheaper
than x, then

    i(x) ≤ i(z) ≤ i(y) ≤ i(x).

So marking all cheap endpoints of the claim still promotes x if it
survives. Its original rank witness is enough. In particular we
must not require deletion of the extra successors obtained by
learning the bins. Each y has precisely D(y) possible marks.
Apply the [promotion bound](CONE_DELETION.md#the-promotion-bound)
to the remaining claims separately at each x using this **same**
deletion for all targets. Add one to the blocker budget for the
boundary. [Pooled search](FRACTIONAL_CLAIMS.md) uses the augmented
transcript with the original families, never the hidden bin indices.
Claims made impossible by the new information may simply be kept
as assertions that cannot hold.

## Many independent partitions

In fact split the endpoints into groups S_j. For each group learn
its own bins as above, at total cost O(∑ |S_j| log(2K_j)). Let V_j
be the union of the original upsets of its endpoints. With i_j
denoting its hidden bin indices, it suffices that

    ∑_j |V_j| + ∑_j ∑_{z in S_j} |{y ≥ₚ z : i_j(y) = i_j(z)}| = O(n).

There may be arbitrarily many groups. We cannot afford a separate
boundary in each blocker for every group.

Give group j one additional mark deleting all of V_j. In a claim
at x, for each cheap endpoint z use its individual same-bin mark
if its bin agrees with x's, and the **group mark** otherwise. At
most d marks suffice. Every claim using a particular group mark
is hit by the same previous boundary at x. Every claim using an
individual mark is hit by that endpoint. This is precisely the
[overlapping deletion sets](CONE_DELETION.md#a-more-general-form)
argument. The display counts all deletion incidences. This version
also applies if we split the upsets among groups, provided each
endpoint uses boundedly many groups and the assigned pieces cover
its upset. Charge one mark per relevant piece and learn the bins
on the endpoint list of each group containing a piece.

## A sparse depth-two example

Take a bipartite graph with N left endpoints and N right hubs, at
most 2Δ neighbours per vertex, and at least ΔN/2 edges. Direct edges
from left to right and give each hub Δ private leaves above it.
There are n = (Δ+2)N labels and O(n) comparisons. Use growing integer
Δ and N ≥ Δ⁴. Assume for every left set A of size at most ⌈N/Δ⁴⌉
and **every** right set B,

    edges(A,B) ≤ 4(|A|+|B|).                                  (1)

Take S to be all left labels. Learn K = Δ⁴ bins at cost
O(N log Δ). In each bin apply (1) to its left labels and its hubs.
Summing leaves at most 8N same-bin edges. A left label reaching a
leaf in its own bin must also be in the bin of the intermediate hub.
Hence at most 8N(Δ+1) strict same-bin pairs start on the left.
The remaining starting labels account for at most n strict pairs.
This proves the theorem's hypothesis for **every order**, for any
matroid and even when all labels may occur as endpoints. Originally
each left neighbour of a hub required a distinct chain in every
leaf's downset. The average original incidence grows as Ω(Δ).

### Why bounded-radius grouping can fail here

Fix any radius bound R. Suppose each left endpoint z is assigned
at most b marks whose deletion sets together contain its whole
upset. Suppose the left endpoints assigned to any one mark have
pairwise graph distance at most R in the original undirected graph.
Allow the deletion sets themselves to be arbitrary. Even if we
require at most D marks per leaf on just a 1−1/16 fraction of leaves,
a girth exceeding 2R+6 implies

    b + D ≥ 3Δ/8.

Indeed choose one good leaf at each hub having one. At most N/16
hubs are lost, hence at least 3ΔN/8 edges remain. For each mark
take the bipartite graph between its assigned left endpoints and
hubs whose chosen leaf it deletes. Keep only original edges.
This graph is a forest. All nonisolated vertices lie in the ball
of radius R+1 about any assigned endpoint, and a breadth-first
tree plus one extra edge would give a cycle of length at most
2R+3. The marks cover every remaining edge by the upset requirement.
Summing their forest bounds counts at most bN left and DN right
incidences. This proves the inequality. It limits full-upset
grouping at bounded distance, even with arbitrary local sorting.
It is not a comparison lower bound for recovering winners.

### Existence of the graphs

For fixed sufficiently large Δ and R take N arbitrarily large.
Use independent edge probability Δ/N. With probability tending
to one every subset of s ≤ 6N/Δ³ vertices spans fewer than 4s
edges. Indeed a union bound for size s is at most

    [(2eN/s) (eΔs/(4N))^4]^s.

The bracket is O(Δ⁴(s/N)³), uniformly below 1/2 for large Δ.
The sum tends to zero by first bounding the geometric tail and
then taking N large for the finitely many smaller s.

The edge count exceeds 3ΔN/4 with high probability by the variance
bound. Remove all edges touching original degrees above 2Δ.
For degree X > 2Δ we have X ≤ 2(X−Δ)²/Δ. Since Var X ≤ Δ, the expected
removal count is at most 4N. By Markov, with probability above
one half we remove at most ΔN/8 for sufficiently large Δ.
The expected number of cycles of length at most 2R+6 is bounded
independently of N by counting vertex tuples. Remove one edge per
short cycle, losing at most another ΔN/8 with high probability.
Thus one outcome has all the required properties. For (1), when
|B| > Δ|A| use the degree bound. Otherwise
|A|+|B| ≤ (1+Δ)⌈N/Δ⁴⌉ ≤ 6N/Δ³, so the small-subset estimate applies.

## Scope

[Lean](../../LinearMatroid/ConeBins.lean) verifies the single-boundary
extension, same-bin promotion from the original rank witness, and
summing the per-bin sparse inequalities. The comparison algorithm,
multiple partitions, probability calculations and graph separation
are written proofs. Nothing here ensures a suitable partition for
every sparse transcript or a short-proof preparation for every matroid.
