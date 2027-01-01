# A directed cut finds rival comparisons without sorting

[Stopping auxiliary repair early](TAIL_VOTES.md) gives linear comparison duels when most true anchor prefixes have bounded directed cut value.

Given two proposed minimum bases A and H at distance d, we want
to rule out at least one as within k replacements of the optimum.
The answer must hold for every completion of the comparisons. The
[general anchor test](SPAN_SLOTS.md) sorts a short list first.
Here are two regimes in which we can skip sorting altogether.

Pick m ≤ d anchors Y from A−H. We will select m outsiders J from
H−A by unweighted search. Our directed cut value g on subsets of
Y is integral, submodular and between zero and m/2. Write K = max g.

* **Small maximum.** A single batch of at most m disjoint comparisons
  certifies combined error at least m−5K. Thus m−5K > 2k suffices.
  For example, take m = 4k+2 and K ≤ m/10.
* **Large middle.** If g(L) > 2k for every subset L of size
  floor(m/2), deterministic linear comparisons suffice. In fact
  it only needs to hold at the actual cheapest half. We can try
  this test first and learn the cut even if the test fails.

Both cost O(k+1) comparisons at m = O(k+1). Only weights are charged.
The first guarantee concerns an actual vote using the replies.
Without that qualification distance d alone already lower-bounds
the sum of the errors, but does not tell us which side to exclude.

## Two bases in each of two matroids

Contract common winners and restrict to the symmetric difference.
By [local completion](LOCAL_LIST.md) each error can only decrease.
Call the resulting matroid M, with complementary bases Y ∪ Z and X
from A and H respectively. Set

    U = M/Z,     V = M*/Z.

Both have basis Y. Choose J ⊆ X a common basis of U and V. This
always exists by matroid intersection. For S ⊆ X the sum of ranks

    r_U(S) + r_V(X−S)
      = r_M(Z ∪ S) − |Z| + r_M(Y ∪ S) − |S|
      ≥ d − |Z| = m

by submodularity with intersection S independent. From here restrict
both U,V to J ∪ Y. Only the two common bases J,Y will be needed.

Scan U cheap first and V dear first, with the same strict order
reversed including tie breaks. The numbers u,v of J labels accepted
lower-bound the errors of A,H respectively, by
[the two scans](ANCHOR_BARRIER.md#two-scans-and-a-single-ambiguous-anchor).
In particular we may use a different completion for each error bound.

## A cut measures competition across an anchor boundary

For L ⊆ Y put R = Y−L and define

    g(L) = min over S ⊆ J, T = J−S of
           r_U(L ∪ S) + r_V(R ∪ T) − m.

Equivalently g(L) is the largest common independent size on J in
U/L and V/R, by matroid intersection. This proves the size bounds
g(L) ≤ min(|L|,|R|). The rank sum is submodular on the full set
L ∪ S, since complement preserves submodularity. Taking intersection
and union of minimisers proves submodularity after minimising too.
For nested L ⊆ L', any minimiser at L can be extended to a minimiser
at L' by union with one there.

If L is the cheapest half, find its last anchor by linear selection.
Take a maximum common independent set for this cut. Compare each
member to that anchor. All cheaper replies count against A since
they win in U after deleting the other outsiders, even with L
promoted. All dearer replies count against H by the reverse argument
with R. Deleting outsiders cannot increase their total win count
since all old anchor winners persist. Thus the two counts certify
g(L) units of error. This also works at any nonempty prefix.

## Finding the pairs when every cut is small

Take a smallest maximiser L. Removing any one member decreases g
by at least one. By diminishing returns and g(∅) = 0, adding them
one at a time gains at least one each. Thus |L| = K. Write R = Y−L.
Choose K outsiders B independent in both U/L and V/R. In particular
R ∪ B is a V basis and L ∪ B is U-independent.

Here is the main observation. In U/(L ∪ B) take a basis I from R,
of size m−2K. In V/B the set R is a basis. For x in J−B call
i in R a supporter if R−i+x is still a basis in V/B.

**If x is a nonloop in U/(L ∪ B) and has supporter i in I,
then x is parallel to i in U/(L ∪ B).** Otherwise B+x would be
independent both in U/(L+i) by nonparallelism and in V/(R−i)
by support. This contradicts g(L+i) ≤ K. In particular x has at
most one supporter in I, since I is independent.

At least m−2K labels of J are nonloops after contracting L ∪ B
in U. Indeed J is independent and the contracted set has rank 2K.
Call these labels T. They are disjoint from B and independent in
V/B because J was independent in V. Each is spanned in V/B by
its supporters, by the fundamental circuit. Since |R−I| = K, at
least |T|−K ≥ m−3K different members of I must occur as supporters.
Choose one witnessing x in T for each such i. These x are distinct.
Compare all chosen pairs.

## A greedy construction suffices

We can avoid maximising the cut. Start with L and B empty. Add
i in R and x in J−B together whenever L+i combined with B+x
is U-independent and R−i combined with B+x is a V basis.
Stop when no extension works. Use the final size t of L instead
of K throughout the pairing and voting arguments. Indeed t ≤ K
by feasibility. The only use of maximality in the parallelism
proof is to forbid precisely this single extension. Thus any greedy
run works and the observed t can give a better certificate.

In particular, for *any* two common bases Y,J of two matroids U,V
on their union we get a structural alternative. Either this greedy
run builds many joint extensions, or a large matching becomes
parallel pairs simultaneously in U/(L ∪ B) and V/(B ∪ (R−I)).
The latter statement precedes the extra contraction of L in the
reverse vote. The original matroid is needed only to supply the
two scans and interpret their errors.

## Reading the votes

Let f count replies x cheaper than i, and h count x dearer. Then

    u ≥ f−K,     v ≥ h−K.

For the forward bound, delete all outsiders except tested x and
B, and promote L ∪ B to the beginning. In the contracted scan
each tested outsider is parallel to its own anchor. With just
anchors R and these outsiders the rank is m−2K, so at most K
of the |R| classes (one per anchor, possibly a singleton) fail
to contribute their first label. This counting argument permits
loops and further parallelisms among the anchors. At least f−K
tested outsiders therefore win. Releasing the promoted labels
preserves every such win, since it can only remove predecessors.
Restoring other outsiders cannot decrease the total outsider count.

For the reverse scan promote B ∪ (R−I) ∪ L, again retaining only
tested outsiders and B. In V/B each tested outsider has exactly
one supporter in I, its partner. After contracting R−I it is
parallel to that partner, since its fundamental circuit uses no
other member of I. Further contracting L preserves parallelism
or turns both into loops. The rank on these |I| classes is at
least |I|−K since I was a basis before contracting L. Thus at
least h−K tested outsiders win. Release and restore as before.

For either bound, a class contributes at most one winner and if it
does, the winner must be first in its class. This proves the bounds
without any assumption on the interleaving of the pairs. In
particular if m−5K > 2k then at least one of f−K and h−K exceeds k.
No scan needs to be run.

## Scope

For private parallel pairs with the same partners in U and V, K = 0
and we recover every pair. At the other extreme, when both matroids
are uniform g(L) = min(|L|,|R|), so the median test works. A direct
sum of two equal uniform blocks illustrates the gap. A middle set
taking one entire block gives zero, but taking half of each gives
m/2 for m divisible by four. The blocks are easy separately. What
we lack is a way to handle all intermediate cuts at linear cost.

[DuelCut.lean](../../LinearMatroid/DuelCut.lean) checks the unit gain
argument, the two rank tests for augmentation, uniqueness, and the
counting implications. Matroid intersection, extracting the pairs
from supports and the scan arguments remain written proofs.
