# Distinct rows and distinct replacements

The [row allocation theorem](PACKET_ROWS.md) paid for every mistake
with a different row. Can the replacement labels also be distinct?
Yes for at least one third of the mistakes, and for all of them when
the active nodes form an antichain. A stronger version preserving
the exact observed row locations fails even in rank two.

Write G,F for the true and proxy bases. Put R = G−F, D = F−G and
d = |R| = |D|. Use the same caps c_v as in the row theorem. At node
v choose X_v ⊆ R−v and Y_v ⊆ D ∩ v of equal size at most c_v,
requiring

    (G−X_v) ∪ Y_v is a basis.

Call these choices a packing if the X_v are disjoint and the Y_v
are disjoint. Let m be the largest sum of the sizes |X_v|. Each
exchange is tested separately at G. We make no requirement on the
result of executing an arbitrary subcollection of the exchanges.

## A two-sided family of necessary inequalities

For **every** X ⊆ R and Y ⊆ D put B_v = X−v and define

    k_v(X,Y) = r((G−B_v) ∪ (Y ∩ v)) − |G−B_v|.

This is the most rows of X replaceable together at v using only Y,
before the cap. After contracting G−B_v take an independent set of
local targets of the indicated rank and complete it from B_v. The
omitted rows give the exchange. Conversely every such exchange needs
its targets independent over G−B_v.

**Cut bound.** The actual pair of bases satisfies

    |X| + |Y| − d ≤ Σ_v min(c_v, k_v(X,Y)).                    (1)

Contract G−X. As in [the row proof](PACKET_ROWS.md#step-1-test-every-subset-of-the-rows),
the |X| proxy winners are all in D. At least |X|−|D−Y| of them
belong to Y. Delete all labels except X and Y. Each of those wins
persists, and the true basis is X. Use the old positions and packet
boundaries even for deleted or contracted representatives.

Apply [local crossing](PACKET_LOCAL.md) to the surviving proxy
winners from Y. At v one uses X and the local targets from Y in
the contracted matroid. Each charge has a different row at this
node, and all charged rows are simultaneously replaceable by
[the local spanning proof](PACKET_ROWS.md#step-2-a-whole-local-set-is-replaceable).
Undo the contraction. These rows are in B_v, so their count is
at most k_v(X,Y). The slice bound still applies by minor
monotonicity. Summing gives (1).

In fact the cap can be recomputed in each test on the restriction
to X ∪ (Y ∩ v) after contracting G−X. This can only decrease it.
One may also use just the maximum observed load over all **two-sided**
tests, allowing both contraction and target deletion.

## Local improvement gives a constant fraction

**Theorem.** d ≤ 3m. It suffices to take any packing in which no
single node can increase its size by replacing its block while
keeping all other blocks fixed.

Let X and Y be all unused rows and unused targets of such a packing
of size m'. Both have size d−m'. At v the quantity min(c_v,k_v(X,Y))
is at most |X_v|, since a bigger block on unused labels could simply
replace the block there. Now (1) gives d−2m' ≤ m'. The argument works
also with the maximum observed two-sided loads as fixed caps.

Consequently one can use the largest packing as an unweighted
obstruction test. For instance, if on each sparse call of size s
every candidate pair admits only packings of size at most s/288,
the proxy misses at most s/96 winners. Under the
[packet cost assumptions](PACKET_SLICES.md#a-sufficient-condition-for-exact-linear-comparisons)
fresh repair gives expected linear comparisons. The packing is
only used in the analysis.

**Antichain case.** If all nodes with positive capacity have
pairwise disjoint leaf sets, m = d. Use the full row allocation,
then independently replace the assigned rows at each node. The
target pools are disjoint. More generally any antichain pays for
all its assigned rows simultaneously, so with at most h active
nodes on a path one gets m ≥ d/h by grouping nodes by active depth.

## Why observed rows alone can fail

Use four nonloops in a binary rank-two matroid. Take a,b independent,
y = a+b and z = b. Add four loops c,e,f,g. Use sibling pairs
(c,y), (z,e), (a,b), (f,g), grouping the first two pairs under v
and the last two under its sibling. Call the node (c,y) alone u.
Caps are two and four. The true and proxy orders are

    P = c a b y z e f g
    Q = c y z e a b f g.

Thus G = {a,b} and F = {y,z}. Consider the actual observed rows in
the [contraction-only tests](PACKET_ROWS.md#step-1-test-every-subset-of-the-rows)
with top-down charging.

| Rows retained | Charge at u | Charge at v |
| --- | --- | --- |
| a,b | b for y | a for z |
| a | a for y | none |
| b | b for y | none |
| none | none | none |

For example with both rows present, the Q prefix before z includes
y. Adding a then spans z. Before y there is only a loop, so the
drop for y requires b. The old key of y at v is already c, forcing
its charge down to u. With either row contracted y wins and z loses.

If rows must occur at nodes where these tests saw them, both nodes
are needed because their observed caps are one. Only y is available
at u, so z must replace a at v. This fails since z is parallel to b.
The unrestricted assignment replaces a by y at u and b by z at v.
Deleting y in the test also exposes b at v. The example therefore
leaves open both the full structural-cap question and the version
allowing observations after arbitrary target deletions.

## Verification

[PacketJoint.lean](../../LinearMatroid/PacketJoint.lean) proves the
abstract packing estimate from the existence of the local blocks
avoiding the used resources. It includes the one-node substitution
argument for a maximum packing. The application of (1), the
antichain argument and the example above are written proofs.
[The checker](../../scripts/check_packet_joint.py) reproduces the
example, computes exact clipped widths by ordered-partition dynamic
programming and tests (1) and the packing bound on small binary
inputs. Full assignments in finite tests do not prove m = d.
