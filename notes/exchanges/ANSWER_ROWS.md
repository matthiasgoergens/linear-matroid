# Packing comparisons forced in opposite directions by two answers

[Passing charges forward](HALL_SPREAD.md) — A relaxed Hall theorem permits passing charges to later winners of the second answer order.

[The two-target theorem](HALL_PAIR.md) proves the one-sided conjecture through rank five together with the two-winner result.

[The ideal cut argument](HALL_CUT.md) gives a necessary strong connectivity condition on minimal antichain obstructions.

[The forest theorem](HALL_FOREST.md) proves a Hall test in arbitrary rank when the auxiliary incidence graph is acyclic.

[One-sided matching through rank four](HALL_TWO.md) follows by keeping the last column out of the scan.

[Delaying Hall test sets](HALL_DELAY.md) proves the one-sided matching for interval orders on the first winners and bounds the general defect.

[Partial winner certificates](PARTIAL_HALL.md) do not suffice for the one-sided matching. The full answer case remains open.

Fix a matroid and a public partial order P. Minimise with strict
priorities. For any two attainable answers G,H let A,B be their
answer orders. Each adds the fundamental inequalities of its basis
to P and closes transitively. Exactly the extensions of A give G,
and similarly for B and H. Write R for their intersection.

**Packing theorem.** We can assign each y in G−H one x in H with

* y before x in A, but x before y in B,
* xy a possible exchange even under R,
* for a fixed x, all assigned targets pairwise incomparable in R.

Thus the selected edges have unit mass or less on every sorted star
under R. Indeed the targets and centres are disjoint, so any label
plays only one role. This packs |G−H| edges even if the maximum
matching of such edges is much smaller.

## Proof

For each y use a G-order delaying y as long as possible. Its strict
prefix U(y) is the complement of the weak A-upset of y. Use an
H-order taking y as early as possible. Its strict prefix V(y) consists
of all strict B-predecessors of y. Order each V(y) by restriction of
one common extension of B. All these choices are attainable since
the specified prefixes are ideals with y available.

Start with U(y) and add V(y) in this common order. Take the first
x that makes y stop raising rank. There is such an x since y wins
over U(y) and loses over V(y). It is outside U(y) and inside V(y),
giving both compulsory comparisons. The set just before this step
is an R-ideal with both labels available. They are parallel nonloops
over it. In particular x raises rank over the smaller set of labels
before it in the chosen H-order, so x is in H.

If y precedes z in R, then U(y)+y is contained in U(z) and V(y)
is contained in V(z). If they used the same x, the set just before
its insertion for z would contain the set for y together with y.
That already spans x. This contradiction proves the antichain claim.

## A consequence for a costly input distribution

Take any law on extensions of P, with random answer G. Suppose every
single comparison gives at most b bits of mutual information about
G, with 0 < b ≤ 1/16. Draw H independently from the answer law.
There is an absolute constant C such that on **each** public sorted
star, the probability of even one comparison forced oppositely by
G and H is at most

    C b / log₂(1/b).                                          (1)

To see this, list the leaves in increasing order. The probabilities
p that the leaf precedes the centre are nonincreasing. For a fixed
leaf, the mass of answers forcing that event is at most
b/log₂(1/p), by averaging conditional relative entropies. Use the
analogous bound for the reverse event. Zero probability events
cannot be forced by a positive-mass answer.

Consider conflicts where G forces leaf before centre and H forces
the reverse. On the segment p ≤ √b, any such G forces the event
at the first entry of that segment. This costs at most
2b/log₂(1/b) in probability. On the segment √b < p ≤ 1/2, G must
force the event at the first entry and H must force the reverse at
the last. Their probabilities are at most b and √b, respectively,
using −log₂(1−p) ≥ p. Independence gives at most b^(3/2).
Skip empty segments. Reverse the list and comparison direction for
p > 1/2, and allow both assignments of the two answers. This proves
(1) without a dependence on list length.

Average the packing theorem over G,H. Divide the selection probability
of each edge by the bound in (1). The resulting masses obey every
[public row constraint](ORIENTED_ROWS.md#a-fractional-obstruction)
since the packing uses at most one edge of each row and any use
forces a conflict. The total mass is at least

    (log₂(1/b)/(Cb)) Σ_y p_y(1−p_y),

where p_y now denotes membership probability. The incident mass at
each y is at least its own summand with the same multiplier. Only
edges with a witness of opposite answer requirements get mass.

In particular the [hard answer law](../prediction/OUTSIDE_ANSWER.md#charge-the-unmodified-answer-entropy)
if linear comparisons fail, with rate parameter L growing and b
of order 1/L, would require total fractional mass Ω(nL log L).
A linear number of labels each have incident mass Ω(L log L).
Pruning vertices of weighted degree below a sufficiently small
constant times L log L leaves a nonempty core. The argument applies
even if we grant all comparisons constant on the support of the law.
This gives a necessary property of hard priors, not a construction
of such priors or an algorithm to rule them out.

## A six-label obstruction to a matching

Over the binary field take columns 1,2,4,5,6,7 in decimal notation,
labelled 0 through 5. Take P empty and complementary bases
G = {0,1,4}, H = {2,3,5}. Here the opposite requirements are exactly
symmetric exchanges. In G coordinates the supports of 2,3,5 are
{1,4}, {0,1,4}, {0,4}. In H coordinates the supports of 0,1,4 are
{2,3}, {3,5}, {2,3,5}. Hence both 0 and 1 can only go to 3.
Hall's condition fails. The packing theorem allows that repetition.

**Open one-sided version.** Fix a particular second order p giving
H. Can one match G−H injectively into H if one requires y before
x in A, x before y only in p, and possible exchange under P?
The ordinary [dot matching](EXCHANGE_COVER.md) uses just one chosen
G-order. The [two-list bound](EXCHANGE_SATURATION.md#two-maxima-per-outsider-for-a-target-set)
uses separate witnesses for possibility and compulsion.

This matters for partial row covers. With such a matching, dropping
all edges touching an exceptional set of h labels would cost at
most h missed winners in addition to the unresolved signed rows for
G. Every remaining matched edge is reversed by p and forced by G,
so its extreme forecast is unresolved just as in the
[oriented argument](ORIENTED_ROWS.md). Distinct matched edges
charge distinct rows. At present we can use the packing above and
pay for an exceptional centre x by the R-width of its eligible
targets, since a single x can repeat. The price for an exceptional
target is one.

[AnswerRows.lean](../../LinearMatroid/AnswerRows.lean) verifies the
trigger, nesting and antichain arguments given the two extremal
order families. The information bound is a written proof.
[Finite checks](../../scripts/check_answer_rows.py) verify the
counterexample and test the packing and open one-sided matching
on 3,000 seeded random binary instances. No one-sided failure was
found. The experiment does not establish that conjecture.
