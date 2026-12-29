# Few tight sets can still hide the competitors

[Local prices](LOCAL_PRICES.md) use small public lists of possible
peers. [Runs of membership](RUN_PRICES.md) build such lists even for
some dense families. Can we always build the lists from the unweighted
matroid when few tight sets explain the actual rejections?

**No.** On a family of transversal matroids partitioned into two
explicit bases, every input in the distribution below has O(n/log log n)
tight sets covering all losers. Yet any fixed graph of n 2^O(L)
possible peer pairs fails even with a fixed preliminary batch of
n 2^O(L) comparisons, where H = 1 + log* n and L = ⌈H log₂(2H)⌉.
This remains true for random graphs and batches independent of the
order. On this family Θ(log log n) preliminary binary comparisons
suffice and are necessary to **choose** the graph and batch at that
budget. This is a preparation bound. Exact optimisation on these
orders then takes linear comparisons.

## What fails

Allow any g groups, chosen in hindsight, each a clique in the peer
graph. Ignore t arbitrary labels and any exchanges certified by
transitive closure of the preliminary comparisons. For each group
use one price at least as high as every remaining source of an
exchange into that group. A remaining loser needs either no remaining
incoming exchange or an incident group priced strictly below it.
Count u failures. This is exactly the one-sided test in local prices.
A directed list of possible co-members can be symmetrised.

For every such strategy, even with the better of primal and reversed
dual chosen after seeing the entire order,

    E[t + u + g] ≥ n/6 − o(n).                                  (1)

This rules out the 0.08n preparation target with g = O(n/L).
It does not rule out other predictors. We allow the algorithm to
know the distribution. The comparison closure for this test uses
the actual comparison answers alone, without extra implications
of the distribution.

## The instance

Use a ≥ 2, d = 3a−1, k ≥ 1 and m = 2k. Words of length d use
symbols 0 through m. Let N count the words with exactly 2a nonzero
coordinates. There is one ordinary label per such word x.

* Each word v with 2a−1 nonzero coordinates names a resource row
  of k distinct slots. It has a zero set of size a.
* An ordinary label can use any slot of any row obtained by erasing
  one of its nonzero coordinates, replacing that symbol by zero.
* Add one private label per slot eligible only for that slot.

Matchable sets form a transversal matroid. Every ordinary label has
2ak neighbours and every slot has am = 2ak ordinary neighbours.
Thus there are N slots, and regularity gives a perfect matching by
Hall's theorem. The ordinary and private labels are disjoint bases
on n = 2N labels.

Choose i uniformly among the d coordinates. Rows with vᵢ = 0 are
free, the others frozen. Call x active when xᵢ ≠ 0. Use the following
strict order, with any fixed tie rules within stages.

1. All private labels on frozen rows.
2. All active ordinary labels, **consecutively by free row**. The
   group at v consists of the m ways to fill its ith coordinate.
3. All inactive ordinary labels.
4. All private labels on free rows.

Once frozen slots are filled, each active label has just one
available row. Thus exactly the first k of every group win and
any one can exchange for any of the last k. The basis is full
after stage 2. Fix k disjoint winner-loser exchange pairs in each
group. Their total number is

    D = N · (2a/d) / 2 = na/(2d) > n/6.

These same pairs reverse in the dual. Each group is contiguous in
both orders.

## A small explanation exists

For each free row take its m active labels together with **all**
private labels on frozen rows. This set has rank at most the frozen
slot count plus k, since only this free row is accessible. Winners
attain the bound, and are cheaper than every loser in this set.
The whole ground set covers all later losers. There are D/k + 1
sets. All possible sets across the distribution can be published
in advance. We do not claim that the small subfamily presents
independence on all inputs.

There is also a pure obstruction to the run lemma without its run
hypothesis. Use just the ordinary labels and the N/k public rows
of eligible ordinary labels. Order free rows first. Every active
label has a unique free neighbour, hence that owner. The collision
argument below implies that grouping even just the active labels
by owner using a fixed sparse peer graph needs Ω(N) pieces on
average. No claim about those raw incidence rows being matroid
quotas is needed. Every ordering of these rows has at least
2aN − (N/k−1) runs across the ordinary labels. Indeed there are
2aN incidences, and adjacent rows can save at most one run each.
Two distinct rows obtained from the same word by erasing different
positions determine that word as their coordinatewise maximum.
This exceeds the run hypothesis for the parameters below.

## One pair helps in at most one world

Two distinct active words in the same group agree outside i. They
cannot agree outside a different coordinate too. Hence for a fixed
graph and batch with b pairs in total, summed over the d possible
worlds at most b groups contain any internal graph edge or queried
pair. This includes all queried comparisons inside the group,
regardless of orientation or whether they concern the fixed matching.

In every untouched group all k matched exchanges are uncertified.
Any increasing comparison path between two group members stays in
their contiguous group. At most t matched pairs overall are spoiled
by exceptions, by disjointness. At most u more lose their target to
failure. Each remaining target needs a covering group. Two such
targets in the same untouched group cannot share one, since the
peer edge is absent. Targets in different untouched groups cannot
share one either. Their exchange intervals are disjoint, and the
price would have to meet both. This works even for the better
orientation. Consequently

    E[t + u + g] ≥ D − kb/d.                                   (2)

The same counting for raw owners loses m labels per touched group
instead of k, and distinct owners cannot share an owner piece.

## The cost of adapting

Take k = ⌈log₂ d⌉. Then n = 2 binom(d,2a) m^(2a),
log log n = Θ(log d), and 2^O(L) = d^o(1). For b ≤ n 2^O(L)
the last term of (2) is o(n). With h preliminary adaptive binary
comparisons before choosing the graph and batch, fix the coins and
take the union of the graphs, batches and paths of all leaves.
Replace b by 2^h(b+h). Thus even h ≤ (log₂ d)/2 leaves (1)
unchanged. Randomisation follows by averaging. For an expected
depth bound discard paths longer than this cutoff, losing at most
D times their probability from the lower bound. Markov then forces
Ω(log d) expected depth to achieve a fixed improvement below n/6.

Conversely compare a private label to any ordinary one. The private
one is dearer exactly when i is in the row's zero set. Any a-subset
is available. Split the coordinates into three sets of sizes a,a,a−1
and locate the right set in two tests. Then binary search, padding
each query to size a with known misses. Once i is known, make a
clique of each active group. Use those groups and put later losers
in arbitrary chunks of size m. These are also cliques at total cost
O(nm) edges. For active losers all exchange sources are either in
their own group or frozen private winners, since the tight witness
contains them all. A cutoff after the group's winners works.
For later losers the end of stage 2 works. This gives t = u = 0
and g = O(n/m). Selecting the cheaper half of each active group
also recovers the exact basis in linear comparisons on the promise.

[Lean](../../LinearMatroid/CoordinateOwners.lean) checks the free-row
rule, pair collision, disjoint interval obstruction, disjoint hit
budget and aggregate loss arithmetic. The matching construction,
transcript argument and asymptotics are written proofs.

The [matching checker](../../scripts/check_coordinate_owners.py) verifies
both bases, the active tight witnesses, each within-group exchange
and the absence of repeated pairs for three small parameter choices.
