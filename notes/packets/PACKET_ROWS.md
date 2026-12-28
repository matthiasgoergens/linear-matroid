# Every missed winner can pay exactly once

[Local packet witnesses](PACKET_LOCAL.md) can use the same outside
row at several nodes. We can reassign rows without any constant loss.
The new assignments keep the local rank bounds, though they can
change which target accompanies a row.

Let G be the true greedy basis in order P and F the packet prediction
in order Q. Put R = G−F and D = F−G. Think of R as rows and D as
targets. Let U_v = D ∩ v and let c_v be the [clipped slice bound](PACKET_SLICES.md)
for outside versus inside v in the restriction to G ∪ U_v,
at clip a_v−1. Set c_v = 0 at the root and leaves.

**Theorem.** There is a partition of R into sets R_v such that

1. R_v is outside v and has size at most c_v.
2. The set (G−R_v) ∪ U_v spans. Thus **all rows assigned to v can
   be replaced together** in G by the same number of local targets.
3. The total number of rows assigned in the subtree of v is at most
   |U_v|.

The replacement in item 2 is local to each node. Item 3 also lets us
allocate distinct target tickets to all rows by going bottom up.
Those tickets need not be the actual replacements of item 2.
We do not assert a simultaneous exchange using the tickets.

There is also a price-sensitive version. Each assigned row x can be
required to have actually occurred as a local charge at v in one of
the contractions below. In particular some y in U_v satisfies

    new_v(y) ≤ P(x) < old_v(y),        Q(y) < Q(x).

No witness search is performed by the comparison algorithm.

## Step 1. Test every subset of the rows

Fix X ⊆ R. Contract G−X. The P optimum is X, since we contracted
only true winners. Of the original Q winners, only targets can
remain as winners. Indeed contraction cannot turn a loser into a
winner, and all common winners were contracted. Thus we have exactly
|X| surviving Q winners, all in D.

Use the original packet keys and positions throughout. The proof of
[local crossing](PACKET_LOCAL.md#why-changing-the-row-is-safe) never
requires its representatives to survive. For each surviving target
y at node v use the local restriction to X ∪ U_v after contraction.
The target still wins in Q and loses in P. Choose its charge from
the top down. At v let A_v(X) be the resulting rows. They are
distinct within v by dot uniqueness. We have

    Σ_v |A_v(X)| = |X|,       A_v(X) ⊆ X − v,
    Σ_{w in subtree v} |A_w(X)| ≤ |U_v|.

The slice bound gives |A_v(X)| ≤ c_v by minor monotonicity.
Different A_v(X) may overlap.

## Step 2. A whole local set is replaceable

Work at v in the same local minor. For a charged dot (x,y), the
union of the strict P prefix of x and the Q prefix **through** y
spans x. This is the defining marginal drop.

Every other charged row u in this union is earlier in P than x.
Only the Q prefix needs checking. If u precedes y in Q, its charged
target z precedes u. The packet of z cannot contain y, because the
packet is contiguous in Q and u lies outside v. So z belongs to an
earlier packet. Consecutive grouping gives

    P(u) < old_v(z) < new_v(y) ≤ P(x).

Consequently all rows in A_v(X) can be removed together. From
the remaining labels recover them in increasing P order by the
spanning property just proved. Undoing the contraction shows that
(G−A_v(X)) ∪ U_v spans in the original matroid.

Thus every A_v(X) is independent in a **single matroid** L_v on R.
Take the dual of the restriction to G ∪ U_v, restrict to outside
rows, and truncate to rank at most c_v. Treat other rows as loops.
For the price-sensitive version also loop any row never occurring
at v in the subset tests. This construction is independent of the
particular test X. In fact we may use the largest observed local
load in place of c_v.

## Step 3. Remove all collisions

Here is a general allocation lemma. Give each tree node a matroid
L_v on a common set R and a subtree capacity b_v. Write l_v for
its rank function. Define

    f_v(X) = min(b_v, l_v(X) + Σ_{children w} f_w(X)).

The function counts the best local loads if a row can be reused
at different nodes. A set S can be assigned **without reuse**, with
local independence and subtree capacities, precisely when

    |X| ≤ f_root(X)       for all X ⊆ S.                         (1)

For completeness, the rank of the assignable sets in subtree v is

    g_v(S) = min_{X ⊆ S} (|S−X| + f_v(X)).                      (2)

Indeed the assignable matroid is the union of L_v with the child
matroids, truncated at b_v. To see the rank formula, recall the
elementary union argument below. Before truncation its rank is

    min_{Y ⊆ S} (|S−Y| + l_v(Y) + Σ_w g_w(Y)).

Substitute (2) for each child with minimisers X_w ⊆ Y. Put X equal
to their intersection, or Y with no children. The combined deletion
cost is at least |S−X|, and all rank terms only decrease on shrinking
to X. Conversely taking every set equal to X gives the reverse
bound. Truncation commutes with the minimum since X=S is available.
This proves (2) by induction and hence (1).

Apply (1) with b_v = |U_v|. For each X the possibly overlapping sets
A_v(X) demonstrate f_root(X) ≥ |X|. This proves the theorem.

### Elementary union argument

For matroids with ranks r_i set h = Σ_i r_i. A partition into
independent sets exists for S if |Y| ≤ h(Y) on every subset Y of S.
Necessity follows by counting. For sufficiency induct on |S|.
If a nonempty proper subset T is tight, partition it first. Every
piece is a basis of its matroid on T. Contract T in every matroid
and use the inequality on T ∪ Y to partition the remainder.
Otherwise choose an element and assign it to any matroid where
it is a nonloop, contracting it there and deleting it elsewhere.
Every nonempty remaining subset had at least one unit of slack.
The empty set starts the induction.

The maximum achievable size on S is min_Y (|S−Y|+h(Y)). Add a
uniform matroid of rank max_Y (|Y|−h(Y)) to absorb the deficit
and apply the partition result. These assignable sets form a
matroid. In an independent set, tight subsets are closed under
union by submodularity. If no element from a larger independent
set can be added, each missing element has zero h increment on
some tight subset. All have zero increment on the union of those
subsets, contradicting independence of the larger set by counting
its elements inside and outside the union.

## How to use this test

For a fixed pair G,F the unweighted test only needs the local ranks.
With B = X−v, before truncation the dual restriction gives

    l_v(X) = r((G−B) ∪ U_v) − |G−B|.

Cap this at c_v and evaluate (1). A single deficient X rules out
the entire candidate pair. For instance if many nodes can draw on
only the same small set Z of rows, set X = R−Z. Together those
nodes can then contribute at most |Z| to the global assignment.

As with [the earlier test](PACKET_LOCAL.md#exact-comparisons-and-limits),
the ranks and assignments concern hidden bases. If on each sparse
call no pair passing (1) has more than m/96 disagreements per side,
fresh repair gives the linear comparison result under the same
packet cost assumptions. Whether cheap layouts always suffice
remains open. A test on unweighted pairs alone can accept pairs
that never occur in the algorithm.

[PacketRows.lean](../../LinearMatroid/PacketRows.lean) checks the
ordering implication and the simultaneous spanning proof from
local dots. The allocation lemma and its application are written
proofs. [The finite test](../../scripts/check_packet_rows.py)
enumerates all row subsets on inputs with at least two promotions,
then exhausts the collision-free assignments using the smaller
observed capacities and allowed row sets. It runs over all 8!
Vámos orders and 3,000 random binary instances.
