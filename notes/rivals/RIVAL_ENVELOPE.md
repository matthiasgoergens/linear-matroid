# Perfect pairing after sorting disjoint groups

[Three-edge shortcuts](THREE_HOP.md) charge repeated batches of rival comparisons only for missing corners of three-edge paths split by the mask.

Suppose we know the internal order of each of some disjoint lists.
Take two compatible greedy bases with d labels on each side of their
difference. We can pair the differences perfectly, using only pairs
**between** lists, with the following simultaneous expected split
bounds. Treat labels outside the lists as singletons.

| Supplied masks | Loss per unit of combined rank deficit |
| --- | --- |
| Two chains, including all unions of their prefixes | 17 |
| k chains | O(√k) |
| All subsets | O(log^(3/2)(2d)) |

The sets can cut through the lists arbitrarily. Even a first batch of
disjoint comparisons gives such a transcript. The √k order is sharp
already with no comparisons by [log prices](LOG_PRICES.md). For general
transcripts [permanent splitting](IDEAL_SPLIT.md) gives a different
theorem, with a larger loss and a restriction to ideals.

The result transfers any suitable **unrestricted** transport estimate
to a matching that avoids known comparisons. It works for arbitrary
matroids. We give a quantitative variant for general transcripts below.

## The transfer statement

Let U,V extend the known comparisons P. Contract common greedy winners
and delete common losers as in [the cover argument](CORE_RIVALS.md).
This preserves the two scans and can only lower the combined deficits.
Call the remaining complementary bases X,Y. Write d = |X| = |Y| > 0.
A pair x in X, y in Y is forbidden if comparable in P. Give arbitrary
masks nonnegative prices. Write

    c(z) = total price of masks containing z,
    D(i,j) = total price of masks separating i and j,
    f(B) = Σ_A price(A) [rank(A) − |B ∩ A|],
    s(A) = 2 rank(A) − |A|,     S = f(X)+f(Y).

In particular |c(i)−c(j)| ≤ D(i,j). Assume that for every two bases
B,C of this reduced matroid and every 1-Lipschitz h under D,

    h(B) − h(C) ≤ L (f(B)+f(C)),                              (1)

where scores on sets are summed and L ≥ 1. No order constraints
are imposed in (1).

* If the bipartite graph of forbidden pairs is a disjoint union of
  complete bipartite graphs and isolated vertices, the minimum cost
  of an allowed perfect matching under D is at most **17 L S**.
* For arbitrary P, if every forbidden pair has D ≤ w, the cost is at
  most **17 L S + 6 L w d**. In particular the first cost bound holds
  whenever comparable pairs across the shores have identical mask
  signatures, regardless of the graph.

For sorted lists the forbidden graph has the first form. Apply
[the two orders theorem](TWO_FLAGS.md), [log prices](LOG_PRICES.md)
or [multiscale assignment](FULL_PAIRS.md) to get (1), taking the
worst constant through size 2d. Pairing costs bound Lipschitz score
differences by summing on the pairs. Finite minimax over prices now
gives the table, simultaneously on every supplied mask A, with the
original deficit 2 rank(A) − |B₀ ∩ A| − |C₀ ∩ A| for the original
answers B₀,C₀. For example the second case of the transfer also works
for arbitrary P and k chains of sets constant on components of P.

## From the assignment dual to two thresholds

A perfect allowed matching exists by [inversions](../exchanges/INVERSION_MATCH.md).
Take assignment dual scores a on X and b on Y with

    a(x) − b(y) ≤ D(x,y) − η     on allowed pairs.

Use η = 0 for the first case and η = 6Lw for the second. Maximising
W = Σ_X a − Σ_Y b gives the minimum matching cost minus dη, since
every perfect matching has d edges. We prove W ≤ 17 L S.

At each label z set

    A(z) = max_x [a(x) − D(x,z)],   B(z) = min_y [b(y) + D(z,y)],
    low(z) = min(A(z),B(z)),        high(z) = A(z).

Fix witnesses x(z),y(z) for these extrema. When A(z)>B(z) the two
witnesses violate a(x)−b(y) ≤ D(x,y), so are forbidden. We call
such a strict violation a conflict.

Use only X labels that maximise somewhere and Y labels that minimise
somewhere as vertices of the bipartite conflict graph. Tag each
positive gap z by the component containing its witnesses. To assign
keys to all vertices, send x to x(x) and y to y(y), using the
component of that witness as key. Any conflict xy remains a
conflict after these replacements by the defining extremal
inequalities and the triangle inequality. A witness and its own
replacement therefore belong to the same component whenever the
witness participates in a witness conflict. Every
choice h of low or high **independently per tag** is 1-Lipschitz.
Indeed both envelopes are 1-Lipschitz. The only extra check is
A(z) ≤ B(z')+D(z,z') for positive gaps with different tags. The
witnesses x(z),y(z') cannot conflict, so the triangle inequality
gives the claim. At zero gaps both choices are A.

For a threshold θ use the sets

    F = {z : c(z)+low(z)/L ≥ θ},
    H = {z : c(z)+high(z)/L ≥ θ},       T = H − F.

Partition T by tags. Put p_z = L(θ−c(z)). Mark x in X ∩ T when
a(x) ≥ p_x, and y in Y ∩ T when b(y) < p_y.

**No marked opposite pair with the same tag is allowed.** A marked
x conflicts with y(x) since a(x) ≥ p_x > B(x). A marked y conflicts
with x(y) since b(y) < p_y ≤ A(y). In the first case all these
vertices belong to one forbidden biclique, as claimed.

For the bounded-width case, any opposite witnesses connected by a
conflict path have distance at most w. Prove this starting at an X
witness x and extending to odd distances along the path. The first
step is immediate. Suppose the previous Y witness lies within w.
The next X witness x' lies within 2w of x, and its next Y neighbour
y' within 3w. Since x,x' maximise somewhere, a(x') ≤ a(x)+2w by
the Lipschitz envelope (at any maximiser x, A(x)=a(x)). Thus
b(y') < a(x') ≤ a(x)+2w. An allowed edge xy' would require
a(x)+6Lw ≤ b(y')+3w, impossible. This proves the induction.
Now marked opposite labels of the same tag are within 3w, using
their two incident conflicts and this bound on the witnesses.
Consequently p_y ≤ p_x+3Lw. Their marking contradicts the allowed
edge inequality again. This proof includes w = 0.

## A cut pays for excess marks

Write q for the number marked and K for the maximum connectivity
of a union of tags in the minor N = (M/F)|T. We claim

    q ≤ |T|/2 + s(F)+s(H) + 4K.                               (2)

Promote H stably and then F stably in each original scan. The total
number of substitutions over both scans is at most s(H)+s(F),
since promotion of H preserves every old winner in F. In T we now
have the two greedy scans of N. Concatenate the tags in the same
order for each scan, keeping their internal orders. This costs at
most 2K further misses per scan by [interleaving](../general/PACKED_FUTURE.md#a-sharp-interleaving-bound).
Match the new differences within each tag by inversion. The internal
orders are unchanged, so the pairs are incomparable in the original
P even if promotion violated P elsewhere.

Keep pairs with both endpoints on their original shores. Each
unmatched common label in T costs one changed membership bit.
Each reversed label costs two and spoils at most one pair. Hence
at least |T|/2 − s(F) − s(H) − 4K pairs survive, by counting the
two bits per substitution across the whole scans. Each pair has
at most one mark, proving (2).

Let R be a fair random union of tags in T, with independent coins.
Connectivity λ in N is symmetric and submodular, so
λ(I △ J) ≤ λ(I)+λ(J) by subadditivity on disjoint differences
and posimodularity. Taking I a maximiser and J = R gives
K ≤ 2 E λ(R). Expanding the two ranks,

    K ≤ 2 E s(F ∪ R) − s(F) − s(H).                            (3)

Consider the number v of X labels above threshold under c+a/L
minus the number of Y labels above threshold under c+b/L, with
equality included. All X labels counted lie in H and every Y
label in F is counted. Consequently

    v ≤ |X ∩ F| − |Y ∩ H| + q
      ≤ (s(F)+s(H))/2 + q − |T|/2
      ≤ 8 E s(F ∪ R).

The second inequality uses that each independent shore meets each
set in at most its rank. The last uses (2) and (3).

## Integrate once

Use the same coins at every threshold, so F ∪ R is the superlevel
set of a single score c+h/L. For any basis Z and either J = X or Y,

    (c+h/L)(Z) − (c+h/L)(J)
      ≤ f(J) − f(Z) + f(Z)+f(J) = 2 f(J)

by (1). Integrating s(F ∪ R) gives the sum of the gaps from X,Y
to the maximum score by greedy, at most 2S. All integrals can be
taken over a common finite interval containing all scores. The
constant terms cancel because the shores have equal size. Thus

    c(X) − c(Y) + W/L ≤ 16S.

Since c(X)−c(Y) ≥ −S this proves the transfer. The only randomness
in this argument is for the proof. A law on matchings can be found
by free structural search in the comparison model.

## Scope and verification

The result supplies a fresh batch of disjoint comparisons after
sorting groups. It does not guarantee how many optimal memberships
these comparisons reveal. The bounded-width error dη can be large
when the groups are replaced by an arbitrary comparison history.

[RivalEnvelope.lean](../../LinearMatroid/RivalEnvelope.lean) checks
the rational envelope inequalities with witness tags, the biclique
marking implication, the local buffered inequalities and the final
accounting. In the bounded-width argument only witness vertices need
component tags. The two numerical shortcut lemmas are used there
instead of assuming all conflict endpoints share a fixed label tag.
The matching construction, connectivity estimate, integration and
minimax remain written proofs.
