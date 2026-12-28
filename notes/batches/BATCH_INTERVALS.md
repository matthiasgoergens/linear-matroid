# Which comparisons work before we know their answers?

Fix an undirected graph G of proposed comparisons. For the moment
there is no initial information. Write D(G) for the **worst**, over
orders of the weights, of the [maximum independent batch gain](../packets/UNSORTED_ANCHORS.md)
after learning all the directions of G. Can a choice of comparisons
rule out a particular batch in every outcome?

There is an exact hitting problem on pairs of labels. It uses two bases
and a permutation of their difference. There is no need to enumerate
orientations of G. This complements the [directed test](BATCH_GRAPH.md)
for a transcript whose outcomes are already known.

## Draw one interval per incoming winner

Let A be the old basis and B the new one. Put X = A ∖ B, W = B ∖ A
and d = |X| = |W|. Skip equal bases. Contract A ∩ B and delete
everything outside A ∪ B. The remaining matroid has disjoint bases
X and W. Its exchanges are exactly the original exchanges between
these two sets, by lifting bases through the contraction.

Place X in any order at positions 1 through d. Write xᵢ for the
label at i. Each xᵢ is the point interval [i,i]. Give each w in W
the closed interval

    L(w) = min { i | W − w + xᵢ is a basis },
    H(w) = max { i | X − xᵢ + w is a basis },
    I(w) = [L(w), H(w)].

The two sets of indices intersect. Otherwise all the X members of
the fundamental circuit of w would be spanned by W−w, implying
that W−w spans w. This is the usual single symmetric exchange proof.

**Theorem.** A batch A → B is possible after some outcome of G
if and only if some placement of X has **no queried pair of
intersecting intervals** on X ∪ W. Thus D(G) ≤ t exactly when G hits
the overlap graph of every such drawing with d > t. This is an
ordinary set cover formulation for the minimum number of fixed
queries. The claim concerns a common guarantee for every outcome.

*Necessity.* Write a,b for old and new positions with b ≤ a.
Every query has disjoint movement intervals [b(y),a(y)] and
[b(z),a(z)], since either label may move alone. Take the X order
from a. For each w the old exchange gives a(x_H) < a(w). The
new exchange gives b(w) < b(x_L) ≤ a(x_L). Thus even after shrinking
the X intervals to points and the W intervals to the indicated
subintervals of the old line, all queried pairs remain disjoint.

*Sufficiency.* Keep each xᵢ fixed. Start w immediately after x_H
and advance it to immediately before x_L. Use separate spare slots
and public tie breaks, with arrivals just after a point placed
before those just before the next point. This ensures strict
separation even for disjoint intervals one position apart.
The old order respects every exchange of X and the new order every
exchange of W. All mixtures preserve every query because the queried
intervals are disjoint. Prepend the common winners and append the
common losers, stationary and in fixed orders. This lifts both
optima and preserves all other comparisons. Cross comparisons
involving those labels may take whichever directions result.
That last freedom is why this theorem is for **unanswered** queries.

For instance, a single query w,xᵢ rules out a drawing whenever i is
in I(w), even if xᵢ is neither of the partners defining the ends.

## Every drawing admits a perfect matching inside its intervals

There is a bijection from W to X with the assigned point inside
each interval. It need not be a matching of symmetric exchanges.

Process x₁,…,x_d successively before the same fixed list of W,
omitting later X labels. Initially every w wins. Each added xᵢ
wins by independence and displaces one w, since W spans and
a longer prefix can only suppress greedy winners on W. This
matches all the labels. If H(w) < i, the preceding X prefix
already spanned w. If i < L(w), every X label through i is
spanned by W−w, so even with all other W labels present w must
win. Both alternatives contradict displacement at i.

Equivalently these are the dots of the [two-order rank table](../exchanges/INVERSION_MATCH.md)
for X first versus W first. In particular every surviving drawing
hides d disjoint unqueried comparisons.

## A second obstruction from disjoint intervals

Let t(G) be the maximum size of a [paired minor](../structure/RECIPROCAL_WIDTH.md#exactly-which-minor-controls-the-worst-order)
in which none of the designated pairs is queried. In a paired minor,
the two sides are bases and corresponding prefixes span equal flats.
Let α(G) be the independence number of the query graph. Then

    t(G) ≤ D(G) ≤ α(G) t(G).

For the lower bound order the pairs consecutively. Each pair becomes
a parallel pair modulo the preceding ones. Move its second member just
ahead of its first member in every pair. None of these comparisons is
queried and every subset of moves preserves all queries. Lift to the
original matroid by placing an independent basis of the contracted
set first and the other labels outside the minor last. If the minor
does not have full remaining rank, greedy extends both bases in
the same way since they span the same flat.

For the upper bound, at a common point of the W intervals all those
labels must be independent in G. Hence we can colour the intervals
with α(G) colours, by increasing left end, reusing a colour only
after its last interval ends strictly before the next start.
Take a largest colour class. Its intervals are disjoint. Match each
w in this class to x_H, necessarily unqueried. Contract the other
X labels and delete the other W labels. In order of increasing H,
each w has the matched x_H as its last fundamental partner, so the
exchange matrix is triangular with diagonal present. By induction
the corresponding prefixes span equal flats. Thus the colour class
has size at most t(G). One can use α of the graph induced on W in
the argument for an individual drawing.

## A sharp test case for the preparation problem

For the uniform matroid of rank r, every I(w) is [1,d]. Consequently
D(G) is the largest d ≤ min(r,n−r) for which there is an independent
d-set W with at least d common non-neighbours outside it. X can have
arbitrary internal comparisons. In particular

    min(r,n−r,⌊α(G)/2⌋) ≤ D(G) ≤ α(G).

For even n, rank n/2, and 1 ≤ t ≤ n/8, guaranteeing D(G) ≤ t
requires and suffices to use Θ(n²/t) fixed queries. For the lower
bound a graph with m edges has an independent set of size at least
n²/(2m+n), by taking vertices earlier than every neighbour in a random
order and applying Cauchy–Schwarz. For the upper bound compare within
each of t balanced groups, reducing α to t.

**Randomisation still needs adaptivity.** D(G) by itself does not
address a private random graph with the input fixed before the coins.
For that model take a uniform random order independent of the graph.
Suppose E m ≤ Cn. In the middle 2s positions, s on either side of the
median boundary, the expected number of internal queries is

    E m · 2s(2s−1)/(n(n−1)).

Discard both endpoints of each such query. If there were j internal
queries there are at least s−2j untouched labels on each side.
Swap that many late labels into early positions by advancing them
to the front of the middle window, using spare slots. All queries
survive every subset of moves. The advanced labels all win and
formerly lost. Thus the expected cap of the actual transcript is at
least s minus twice the displayed expectation. Taking
s = ⌊n/(32(C+1))⌋ gives Ω(n/(C+1)) for fixed C and sufficiently
large n. Averaging gives a fixed hard input. Ordinary adaptive
selection settles every membership in linear comparisons here.

The [hidden subcube exposure](../lower-bounds/BATCH_BARRIER.md#even-prediction-needs-adaptive-comparisons)
gives a stronger round obstruction for binary matroids. In each
surviving four-label block start at a_T,b_T,a_S,b_S and advance
a_S just past b_T. The projected columns there are e_T, e_T+e_S,
e_S, e_S, so this gains one label. These choices are simultaneous
across all surviving blocks and preserve every query. Therefore the
actual transcript has cap at least (n−Z)/4, where Z is the number of
labels in discarded blocks. The same exposure bound forces
Ω(n log⁽ᴿ⁾ n) expected comparisons for fixed R rounds to get expected
cap ≤ cn for any fixed c < 1/4. In particular an O(n) preparation
achieving o(n) cap in general must use Ω(log* n) rounds on that family.

## Checks

[BatchIntervals.lean](../../LinearMatroid/BatchIntervals.lean) proves both
directions on the core from the two exchange relations and their
endpoint definitions. Its matching theorem uses the rank dots, assuming
the two prefix span implications and that the two scans give the two
disjoint bases. The matroid interpretation of these hypotheses, lifting,
packing and complexity bounds are written arguments.

[scripts/check_batch_intervals.py](../../scripts/check_batch_intervals.py) compares the
interval criterion to enumerating all orientations and applying the
directed graph test. It checks 27,380 ordered basis-pair and query-graph
combinations and 12,558 matching positions in small binary examples.
