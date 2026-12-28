# A full tree of correlated rare moves

This develops the [displaced pairs proposed on wild-labels](https://github.com/matthiasgoergens/linear-matroid/blob/wild-labels/DEVIATION_MASS.md).
We account for the random anchor boundaries, conditioning on the
earlier splits, and dependencies between the destinations.

**Result.** For one sequence of order laws the [stopped-path
client](STOPPED_PATHS.md) with the [ramp trigger](../general/CHANNEL_RAMPS.md)
on a pair matroid uses Ω(n log log n) expected comparisons, even
allowing exact simulation and caching. The entropy is in the
nonpredicting splits above the density cutoff. For every fixed
positive sampling coverage, even the best hidden projection to an
independent-key model has Ω(n log log n) information cost.

Yet [shared inputs](../entropy/READ_KEYS.md) give **linear expected comparisons
on every matroid** under these very same order laws. The pair
matroid itself just needs one comparison per pair. This separates
methods of proof and supplies a test for changes to the client.

## The order

Let b tend to infinity, D=2^b, W=2^(4D), n=W 2^D and L=1+log₂ n.
Use 2^D locations named by binary words of length D, in lexicographic
order. At each location put a fixed guard list before the variable
labels and another after them. Give it a multiple of b+1 home pairs
as close as possible to W/4, and split the rest of its W home
labels equally between the guards. Guards have fixed IDs and order.
Use rank-one pairs on the variable labels, with guards as coloops.

One member of each pair is the resident, always at home. The
satellite independently enables a move with probability 1/8.
Otherwise it stays at home and a private fair bit chooses the order
of the pair. An enabled satellite moves to the location obtained
by flipping home bit J, numbered from the most significant end.
Order the variable labels within each location by original pair
ID, then by the internal coin if needed.

In each group of b+1 home pairs put one independent fair bit on
each edge of the complete graph on those pairs. The b incident bits
at vertex i, in public neighbour order, encode Jᵢ−1. Groups are
independent. Each J is uniform on 1 through D. The moving keys can
be realised in disjoint slots with the resident at the centre of
its home slot and the home satellite on the indicated side. Add
tiny independent continuous jitters. Each primitive variable feeds
at most two keys. Joint key laws are dominated by twice the product
of the marginals since any two share at most one fair bit.

## Why the random anchors respect the first D levels

Use the usual uniform sample of ceil(n/L) anchors and balanced
median splits of their sorted list. With probability 1−o(1) all
top D levels put their boundaries in the guards between the intended
dyadic children. Also each inter-location guard contains a sampled
anchor. Both properties are visible from the sorted anchor IDs.

Indeed the expected number of variable labels per location equals
its home population by symmetry of each move. At each of the two
ends of an inter-location guard the random prefix size has variance
O(n(b+1)), summing independent group variances bounded by squared
group sizes. Conditional on the order the sample prefix count is
hypergeometric of variance at most n. Thus its unconditional
variance is O(n(b+1)). Its mean is on the appropriate side of the
nominal boundary sample rank by Ω(W/L). Rounding through the median
recursion changes a boundary rank by at most O(D), negligible here.
Chebyshev and a union bound cost O(2^D n(b+1)L²/W²)=o(1). The
chance of missing any guard also tends to zero by the same estimates.
In particular the balanced tree has ample depth.

Work on these good sorted transcripts. The guard anchors identify
each sampled variable label's location. Conversely those locations
and the tie bits of sampled intact pairs determine the sorted list.
Before the first D levels finish we use a fixed breadth-first
schedule and the original client, with no extra tests or removals
except those specified by the trigger. Ignore private lookahead.

## Why the trigger never predicts there

At any such node the earlier masks tell us which satellites already
moved. Once separated, all later branches of a satellite are known
since the changed bit is known. Sampled satellites have known paths
as well. All random bits of the next split therefore amount to
indicators that previously unseparated, unsampled satellites move
at this level. A resident is present with each such satellite.
No independence of these indicators is assumed.

For each relevant satellite write pᵢ for its conditional probability
of moving now. Its probability of moving at any remaining level
is at most 1/8. To see this, even fixing all shared bits and all
other private coins, the earlier information about this unsampled
satellite only rules out earlier departures. It never rules out
staying. Its private home tie is still fair. Thus its resident's
current winning probability lies between 7/16 and 9/16. A departure
now makes the resident's exact answer certain. Putting P=Σ pᵢ and
using m for node size gives

    g ≥ P/8,      T ≤ Σ H₂(pᵢ) ≤ P log₂(em/P).

Here g is summed squared movement of conditional winner probabilities
and T is the conditional split entropy. The gain estimate uses
only the resident coordinates and only on departures. For T>0 put
θ=T/m and B=log₂(2/θ). Then P ≥ T/(8B), by substitution in the
increasing upper bound (log₂(8eB/θ) < 8B for B≥1).
Thus g ≥ T/(64B). Use any sufficiently small trigger constant
c < 1/64. Above density 1/L no prediction is made, and below it
the client does not try. This proves the claim inductively. It
would be invalid to infer it merely from the initial split law.

## The bill over the whole tree

The full location vector has entropy Ω(nb). Given the independent
enable flags each edge bit incident to at least one enabled vertex
is visible, with probability at least 1/8. There are Θ(nb) edge
bits. The sorted sample conditional on the independent anchor IDs
costs at most log₂(ceil(n/L)!) = O(n) bits. On good transcripts
all variable locations are recovered from the first D split levels.
Bad transcripts lose o(nb) bits since there are at most (D+1)^n
vectors. Thus the sum of expected split entropies there is Ω(nb).
Equivalently any exact simulator of these responses needs that
many comparisons on average by binary coding, even given the
sorted anchors. The density cutoff loses only O(n) bits by the
size sum. This proves the stated lower bound for that client.

In fact a constant fraction of expected label visits are in the
rare regime. At depth j < D a node covers 2^(D−j) home locations.
Write M=W 2^(D−j). For its deterministic dyadic interval count
all departures by home pairs at the current level. This count
has mean Θ(M/D) and variance O(M(b+1)) by independence across
groups. Its conditional mean before the split has no larger
variance. Use the full history on good paths and a dummy transcript
on bad paths. On good paths this conditional mean bounds P from
above. Thus except with probability O((b+1)D²/M), P=O(M/D) on
good paths. The variable population in the dyadic interval has
mean Θ(M) and variance O(M(b+1)) too. Indeed sum independent group
variances, each bounded by the group maximum times its expected
contribution. The fixed guards add at most O(M). Thus m=Θ(M)
on good paths with the same exception allowance. Even bounding
T by n on these individual exceptions costs o(n) over all nodes
since M≥W and there are fewer than 2^D nodes.

Thus T=O(m b/D) except for negligible contributions. Nodes with
T below a sufficiently small constant times m b/D cannot supply
the whole Ω(nb) bill. Neither can nodes with g above a sufficiently
large constant times m/D by the total variance budget n/4 on these
levels. The remaining Ω(nD) expected label visits have
θ=Θ(b/D), B=Θ(b) and g=Θ(T/B).

## Why product projections cannot explain it

Let S be any hidden subset, even chosen with knowledge of the
order, retaining each label with probability at least a fixed γ>0
conditional on that order. Write U for its induced order. Even
allow a latent Z and arbitrary independent-key reference laws Q_{S,Z}.
Then

    I(Z ; U | S) + E KL(law(U | S,Z) || Q_{S,Z}) = Ω_γ(nb).

Indeed mark the enabled satellites in S. Their expected number is
Ω_γ(n) since enablement is visible from the order. Within each
group with t marked vertices there are binom(t,2) shared edges.
Convexity over Θ(n/b) groups and histories gives Ω_γ(nb) expected
edges. Fix a red-blue colouring of the vertices cutting at least
half this expectation by averaging.

Send side information F consisting of all enable flags and, per home
location and colour, counts of marked satellites at each destination.
This costs O(n) bits since 2^D D log₂(n+1)=o(n). From S,F and the
red suborder alone, read the destination of every marked red label
by splitting the list for its home at the specified counts. Hence
the red suborder determines the shared bits on every cut edge with
two marked endpoints. So does the blue suborder. Put residents and
guards on either side. Given S,F those shared bits have entropy at
least the expected number of such edges minus O(n). Indeed the whole
edge tape starts uniform, S,F cost O(n) bits, and all unused bits
can be sent literally given S,F. The selected index set is known
from S,F even when the selection was adaptive.

Consequently the red and blue suborders have mutual information
Ω_γ(nb) given S, since removing F loses at most H(F). Adjoining Z
on one side bounds this by I(Z ; U | S) plus the conditional mutual
information given S,Z. The latter is bounded by the displayed KL
by projecting the independent reference to the two suborders.
This rules out the bounded-coverage product explanation even if
only single-label coverage is required.

[Checks](../../scripts/check_rare_tree.py) enumerate individual satellite laws and
small correlated groups, and sample anchor placements. They do not
implement the entire client. [Lean](../../LinearMatroid/ReadKeys.lean)
checks the gain and induced-edge arithmetic. The asymptotic and
probabilistic arguments are written proofs.
