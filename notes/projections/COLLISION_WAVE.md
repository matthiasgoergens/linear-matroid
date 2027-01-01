# How far can a repeated nomination spread?

[Nomination tails](NOMINATION_TAIL.md) skip long collision paths by dropping representatives and charge the remaining rank to fractional group overlap.

A large group of projections can be cheap to combine. If 1,000
positions have already produced 999 distinct winners, the merged
projection needs just one more winner. Finding it can make the
group collide with a previously separate group.

We bound how far that effect can spread, relative to **any hidden
grouping**. If the hidden grouping has e duplicate positions in
total, at most e more groups need to be set aside per round.
The number of rows in those groups does not enter this count.

This is for exact reads. [Collision partition](COLLISION_PARTITION.md)
also handles hidden deletions and noisy reads, with a different
charge depending rapidly on the size cap. Here we can allow
unbounded group sizes, charging the number of *new* winners.

## The algorithm on arbitrary matroids

Fix a basis W and a set T of q rows of W. As usual F(S) denotes
the greedy basis after contracting W − S, excluding contractions.
Every label still competes unless contracted. Then |F(S)| = |S|
and F(S) ⊆ F(R) if S ⊆ R, by diminishing returns. In particular
all answers certify actual global winners. Start with any partition
of T whose individual answers have been computed. Singleton parts
need only batched minima.

In one round join parts whose answer lists intersect and find the
connected components. For a component with union S let U be the
union of its answers and put

    h = |S| − |U|.

Merge the component if h ≤ k. Otherwise leave all its parts alone.
Make the choices simultaneously. For an accepted merge contract
(W − S) ∪ U and compute the remaining free basis, adjoining it
to U. This works because U ⊆ F(S), so the extra contractions
force only winners and leave the remaining winners unchanged.
The residual rank is exactly h. Old certificates persist even
through merges. Answer lists use label identity, including when
multiple labels share a price key.

On m keys each round costs expected

    O(m log₂(2 + kq/m))

comparisons, since Σ h² ≤ k Σ h ≤ kq over accepted components.
Use [batched jumps](../batches/SPAN_BATCH.md#a-tool-for-small-budgets)
on rank over whole keys and expand the jump bundles in their fixed
internal orders. Contracting a winner does not require learning
its position among the other winners. Skip zero ranks.

## Compare with a hidden partition

Group the initial parts into arbitrary parents P, unknown to the
algorithm. They partition T. Write

    e = q − |⋃_P F(P)|.

Run the same capped algorithm separately inside each parent for
analysis. Let u_P(j) be the number of distinct winners found
inside P after j rounds, counting the initial answers at j = 0.
Write a_P(j) = u_P(j+1) − u_P(j). For a list of nonnegative
numbers let top_s be the sum of the s largest, taking the entire
list if it has fewer than s entries.

After t global rounds the number of winners of F(T) still missing
is at most

    e + Σ_P (|P| − u_P(t))
      + Σ_{0 ≤ j < t} top_{(j+2)e} (a_P(j) : P).                (1)

The last sum can also be replaced by

    top_{(t+1)e} (u_P(t) − u_P(0) : P).                        (2)

Both bounds hold at once for all partitions on the actual order.
No partition is needed to stop early. The missed count is exactly
q minus the number of distinct winners already found.

In particular suppose each parent has at most k repeated positions
in its **initial** lists, and would be resolved in isolation by t
rounds. The global miss count is at most

    (1 + (t+1) k) e.                                           (3)

A parent can have arbitrarily many additional distinct nominations.
Every internal merge fits the cap since the duplicate count inside
a parent never increases. An isolated round with a collision reduces the number of
parts, so the initial number of parts minus one always suffices
for that parent. A smaller depth needs its own justification.

### The propagation bound

Initially mark at most e parents so that the remaining parents
have mutually disjoint answers F(P). For each repeated label mark
all but one of its owners. Multiple marks of a parent cost once.
Let A be the union of the marked parents. Maintain that current
parts in A stay within A, and the other parents have exactly their
isolated states.

At the start of a round write L for the union of F(P) over the
unmarked parents. We have

    |F(A) ∩ L| = |A| + |L| − |F(A) ∪ L| ≤ e.

Indeed |A| + |L| = q by disjointness, and F(A) contains every
original marked parent answer. The inequality holds after any
enlargement by whole parents. We never have to compute F(A).

Set aside every unmarked parent whose answer meets F(A). There
are at most e of them because their answers are disjoint.
A collision path from any other unmarked parent stays inside that
parent. It cannot leave directly for a different unmarked parent,
and its first step into A would use a label in the displayed
intersection. Thus all remaining parents undergo the exact same
round as in isolation. Mark the set-aside parents permanently.
All new parts outside the surviving parents lie in the enlarged
marked region. This proves the invariant, with at most (j+2)e
marked parents after round j+1.

A parent first set aside before round j+1 retains all its isolated
answers through j, by nesting. Initially marked parents retain
their initial answers. Compared to the isolated runs we therefore
lose at most the gains in each round from the parents marked by
that round. Sum over the parents, also paying e labels outside
the original parent answers. This proves (1). Charging all gains
of the final marked parents gives (2). For (3) each such parent
can gain at most k more winners than it had initially.

### A single collision can travel for arbitrarily long

Take coordinate rows b₀,…,bᵣ₋₁ over the binary field. Put
vᵢ = bᵢ + bᵢ₊₁ for i < r−1 and vᵣ₋₁ = bᵣ₋₁. Order the v's
by increasing index before the rows. Singleton rows 0 and 1
both nominate v₀. Each later row i nominates vᵢ₋₁. A merged
prefix of s rows returns the first s columns by triangularity.
It therefore meets the next singleton and no other. Every round
has one new neighbouring row and one unit of residual rank.
With singleton parents e = 1, yet the global union is missing
the last winner until round r−1. This shows long propagation,
not a growing error lower bound. In particular it would be
wrong to infer the number of rounds from the initial deficit.

## Uses for optimisation

On ordinary n-label matroids take T = W, start with singletons
and use k ≥ 1. The recovered set has only winners. Contract it
and use [low-rank repair](../repair/ROOT_REPAIR.md) at zero
forecast. With H = 1 + log* n and L = ceil(H log₂(2H)), a miss
bound z gives expected comparison cost

    O(n (1 + t log₂(2+k)) + z L log₂(2L)).

In particular for fixed k,t a hidden partition with the properties
of (3) and e = O(n/(L log₂(2L))) suffices. This is a one-sided
criterion on the original order. No promise on a reversed dual,
future minor or alternative order is needed.

For [gap projections](../packets/GAP_PROJECTION.md), the initial
gaps can overlap. Use the following reduction to disjoint parts.
Take all nonanchor W labels. In each piece run the donor queue on
these labels, matching to later gaps. Let T be the union of the
unserved labels across pieces. Assign each member of T to one
piece where it was unserved. These are the disjoint initial parts.
Each has size at most the piece size, so the initial batch fits
the earlier budget. It can also be combined with the original tests.

For each remaining compatible order agreeing on the anchors, at
most 2D d e₀ labels of W − T lose, where e₀ is the cutoff error
parameter. Anchor winners persist and every other target has all
its donors. Apply the [whole-key veto proof](../packets/KEY_DONORS.md#sample-keys-then-veto-individual-labels)
to the false targets alone, retaining their assigned donors.
Let U be the final merged answer union. It lies outside W − T
and consists entirely of certified winners on every completion
after logging the tests. The fixed prediction (W − T) ∪ U thus
has at most 2D d e₀ false positives and misses at most

    2D d e₀ + q − |U|

true winners. The Hamming diameter is at most 8D d e₀ + 2(q−|U|).
Only the prediction analysis uses the unserved labels as possible
errors. The algorithm never forces the possibly false predictions
in the final solve.

This supplies the paired recursion whenever the expected right
side is at most ρλm/4 at the required nodes. In particular the
[improved block rate](../packets/GAP_PROJECTION.md#exact-recursion)
still follows if the expected miss bound in (1) or (2) is at most
a fixed multiple of l g' there. We can take k polynomial in b and
t = O(b^(1−σ)/log₂(2+b)), since q ≤ bm and the local budget is
O(m b^(1−σ)). The hidden parents and their comparison with the
algorithm need hold only on the actual input, since q−|U| is
observable. Nothing here guarantees small overlap or shallow
merging on every matroid.

## Checks

[CollisionWave.lean](../../LinearMatroid/CollisionWave.lean)
proves the intersection charge, counting affected parents,
isolation along paths, accumulation, residual rank arithmetic
and the loss for an individual parent. The matroid interpretation,
round invariant and full complexity analysis are written proofs.
[Small binary checks](../../scripts/check_collision_wave.py)
tested 124,416 hidden-partition and round combinations. In 28,683
the missed count exceeded e plus the isolated misses, so dropping
the propagation term outright fails. The script also checks the
path example at ranks 3 through 14.
