# Pairing the differences between two optimum bases

[Disjoint possible exchanges](EXCHANGE_COVER.md) pay for each missed
winner. This lets a rank-slack prediction leave some pairs unresolved,
even when those pairs form a dense graph.

[One matching inside two exchange partitions](DOT_CELLS.md) works
for **every matroid**. Each disagreement pair is connected by reversed
exchanges at both bases. The paths can differ. Lean proves this from
the rank axioms.

**Update.** [A Hall argument](EXCHANGE_PACKING.md#a-feasible-inversion-matching)
gives a different matching with exchange feasibility at the first basis.

**Update.** [Partial inversion matchings](../cuts/MASK_TRANSPORT.md#when-the-pairs-must-reverse-order)
can respect block boundaries at a cost in unmatched labels.

**Theorem.** Take any two strict orders P and Q of the same matroid,
with greedy minimum bases G and H. There is a bijection from G−H
to H−G such that every matched pair x → z satisfies

    x precedes z in P,     z precedes x in Q.

This pairs *all* the disagreements simultaneously. We make no claim
that swapping x and z preserves either basis. The theorem and the
symmetry of the construction under reversing the roles of P and Q
are [proved in Lean](../../LinearMatroid/InversionMatch.lean) using only
unit rank increments and diminishing returns.

## Where the pairs come from

Lay out the labels in P order down the rows and Q order across the
columns. For row x and column z take S to be the union of the strict
prefixes before x and z respectively. Place a dot if

    r(S+x) + r(S+z) > r(S) + r(S+x+z).

For fixed x, read its marginal rank as we add the Q labels one by
one to its P prefix. It starts at the greedy bit for x in P, never
increases and finishes at zero. The dots are exactly the drops.
So every G row has one dot and every other row has none. By symmetry
the same holds for H columns.

Follow each dot from its row label to its column label. A nonloop
x → z moves strictly later in P and strictly earlier in Q. Otherwise
one label was already present in S and the inequality fails. Thus the
arrows form loops and disjoint paths, with isolated unused labels.
The paths start in G−H and end in H−G. Pair the endpoints. Transposing
the table reverses all paths.

Lean uses the first drop directly, proves the transpose rule by rank
arithmetic, then follows nonloops with the remaining Q position as fuel.
See `matching`, `reversePair` and `inversion`.

## A local test for the posterior approach

Draw P and Q independently from any prior on the hidden order.
Choose **any** such inversion matching for each realisation, even
one chosen to favour a particular neighbourhood A and pivot y in A.
Let B(A) count matched pairs with exactly one endpoint in A.
Write p_y for the probability that y wins. Then

    ∑_{x in A} Cov(1[x precedes y], 1[x wins])
        ≥ p_y(1−p_y) − E B(A)/2.                              (1)

This gives a different penalty from the [local rank defect](../prediction/LOCAL_SIGNAL.md).
It can use the joint law of answers and orders, including alignments
between labels that cannot be exchanged in the matroid.

**Proof.** Write D(x) for the indicator that x precedes y in P minus
the corresponding indicator in Q. Twice the left side is the expectation
of

    ∑_{x in A} D(x) (1[x in G] − 1[x in H]).

An internal arrow x → z contributes D(x)−D(z) ≥ 0 by the two order
inequalities. It contributes exactly one if incident with y. A crossing
arrow contributes at least −1, and exactly zero if incident with y.
Thus the displayed sum is at least the indicator that y changes
membership minus B(A). The probability of change is 2p_y(1−p_y).

For example take two parallel classes {a,c} and {b,d}, each of rank
one. Give equal probability to orders a b d c and c d b a. For
A = {a,d} the outside winner forces the local basis, giving expected
rank defect 1/2. But for distinct draws we can pair a with d and b
with c, reversing the arrows as needed. No pair crosses A. Formula
(1) gives the exact covariance 1/4 for comparing a with d. This
example also shows why minimising crossings can improve on taking
the dots literally.

## A sufficient condition for linear comparisons

For each diffuse prior in the [posterior reduction](../prediction/POSTERIOR.md),
it suffices to find y and A of bounded size for which the right side
of (1) is at least a fixed positive c. Some comparison then has
covariance at least c/(|A|−1) with one membership bit. By conditioning
on its binary result, expected squared movement in that coordinate
is at least 4c²/(|A|−1)². All choices can use uncharged computation
on the prior. For fixed A the best penalty can be found by a
minimum-cost perfect matching per pair of orders, costing one for
a crossing and zero otherwise, using only inversions between the
disagreement sets.

The global choice A = E also gives an exact accounting identity.
Summing over pivots, twice the sum of the [pivot slacks](../prediction/PIVOT_GAIN.md)
is the expected sum over matched arrows of their lengths in **both**
orders, counting positions consecutively. Each arrow contributes one
for each pivot in the half-open interval after its tail through its
head in P, and similarly in reverse in Q. This holds for every choice
of inversion matching. Long arrows therefore help globally, while
small sets with few crossings help locally. We have no proof that
these two cases suffice. The posterior applications here are written
arguments. The Lean proof covers the structural theorem.
