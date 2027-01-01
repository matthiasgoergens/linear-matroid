# Finding the first reliable winner can cost logarithmically many comparisons

[Hidden affine fibres](HIDDEN_FIBRES.md) strengthen the binary lower bound to 2^Ω(√log n) for any fixed advantage.

[Scrambled field symbols](FIELD_REPORTS.md) raise the startup bound to a power of n over growing finite fields.

Can we win the [one-sided report game](../prediction/FLAT_GAME.md)
by finding just one promising small group? There is a startup cost,
even on binary matroids. We modify the [lattice example](LATTICE_ROUNDS.md)
to hide **every** boundary label by translating the boundary itself.

## Result

For infinitely many n there is a binary matroid with two public
complementary bases and a known prior on strict orders such that

* A player must name one label and guess its membership in the minimum
  basis. For any fixed advantage over 1/2 this takes Ω(log n) expected
  comparisons, even with full adaptivity and private randomness.
* On every order in the support, O(log n) comparisons identify
  Θ(n^(5/6)) guaranteed winners. A further at most n/2 comparisons
  recover the entire answer.
* Even allowing abstention, if a player names at most s labels per
  run, with q actual guesses, e errors and c comparisons, then for
  large n

      E[q − 128e] ≤ O(s / log n) E c.                           (1)

  Thus a fixed positive price per comparison cannot be beaten with
  s = o(log n). Conversely for every fixed price a sufficiently large
  constant times log n reports suffice on these priors.

The matroids are strictly balanced. Every nonempty proper X satisfies
2r(X) > |X|. Girth and cogirth tend to infinity, and the maximum of
2r(P) − |P| over true prefixes is o(n). The lower bounds also hold
with all the support promises of the flat game, as detailed below.

This rules out a bounded output cap in a universal positive-price
test. It leaves open constant comparison cost **per guess** with
larger batches. Indeed the example is easy in that model.

## Wrapped shifts

Let p ≥ 2 be a power of two, m = p³, and use the additive group
V = (ℤ/mℤ)². There is a row label and a column label at each point,
so n = 2m². Use the binary representation [I | A]. Column y of A
is supported on rows y−s for the p+1 shifts

    s(u) = (u,−u²)    for 0 ≤ u < p,     and    (0,−1).

The shift matrices commute. Raising their sum to the m-th power in
characteristic two gives the sum of their m-th powers, hence A^m = I.
Thus the columns are another basis. The regular bipartite support
graph is connected since zero is a shift and (1,−1),(0,−1) generate V.
If X were tight it would have equally many rows and columns, with
every selected column supported on the selected rows. Regularity
then isolates those vertices, proving strict balance.

Any two distinct columns share at most three rows. For differences
of two parabola shifts the first coordinate fixes the nonzero
difference of the indices and the second fixes their sum. Here
integer differences are recovered from residues since their
magnitudes are less than m/2. Using the extra shift in either
position adds at most two possibilities. The same holds for rows.
In a dependence using j columns, one column alone therefore gives
at least p+1−3(j−1) coordinates that need cancelling by identity
elements. This proves girth Ω(p), and transposition gives cogirth.

## The prior

Choose v uniformly in 0,…,p−1 and b independently uniformly modulo m.
Give point (x,z) the score

    a(x,z) = (2vx + z + b) mod m,      in 0,…,m−1.

List rows in decreasing score with public tie breaks. The first p²
score levels (scores at least m−p²) are boundary rows. Leave these
as singletons. For every other row t replace it by the consecutive
pair consisting of t and column t+s(v), in independent fair order.
Append unused columns in public order.

Each boundary row wins. In every pair the earlier label wins and
the later loses. Indeed column t+s(v) contains t. Its other rows
have scores above a(t) by

    (v−u)²   for u ≠ v,      v²+1   for the extra shift.

These differences are positive and at most p², so there is no
wrap at any paired row. All those other coordinates have already
been spanned. At the end all leftover columns lose. The prefix
surplus rises to mp² at the boundary, oscillates between mp² and
mp²+1 during the pairs, and falls to zero. Thus its peak is n/(2p)+1.

Two properties are crucial. Every fixed label is a singleton with
probability 1/p, since the offset is uniform even conditional on
the direction. Every fixed pair of distinct labels is a designated
pair with probability at most 1/p, since its displacement determines
v. These are unconditional estimates. Posterior probabilities may
be much larger.

## Paying for adaptive comparisons

Fix private coins. At any leaf, condition also on the direction and
offset. Every pair whose endpoints were never compared still has a
fair orientation. Flipping that coin changes no comparison on the
path, as the endpoints are adjacent. A guess on such a label has
zero expected contribution to q−2e.

Truncate at depth h ≥ 1. Count all reports of paths reaching depth
h against s Pr[c ≥ h]. At each earlier leaf the expected number of
reported singletons, including the probability of reaching the leaf,
is at most s/p by the fixed-label estimate. At each internal node
above depth h pay two reports if the comparison hits a designated
pair, costing at most 2/p including the probability of reaching the
node. Each node has a fixed query before we condition on reaching it.
Since reports are on distinct labels these charges cover all remaining
positive contributions. Thus

    E[q−2e] ≤ s E c / h + ((s+2) 2^h − 2)/p.                    (2)

Take h = floor((log₂ p)/2). For one mandatory guess the left side
is twice the success advantage. This proves the first lower bound.
For (1), every deterministic tree asking a question at the root has
E c ≥ 1, so the last term is absorbed for s ≥ 1. A tree asking
nothing has nonpositive expected q−128e, since each label has error
probability at least (1−1/p)/2 in either polarity. Average over
private coins **after** this distinction. This handles rare attempts
and arbitrary stopping times.

## Where to spend the first comparisons

Within each of the two lines x = 0,1, row order is a cyclic rotation
of descending z. Locate the first row on each line by binary search.
For z > 0 the predicate “row z precedes row 0” holds exactly through
the first row's coordinate, including the case of an empty true set.
The two coordinates are m−1−b and (m−1−b−2v) mod m. Their modular
difference is 2v, determining v. We now know every boundary winner
and exactly which comparisons read the remaining coins. In particular
the initial cost can be shared by many reports.

## Full support variant

For any fixed d and sufficiently large p, mix in mass 1/p uniformly
on all orders with prefix surplus at most n/d. This adds at most s/p
to the right of (2), and no-query strategies still have nonpositive
expected q−128e. The [support extension argument](../prediction/FLAT_GAME.md#restoring-the-support-conditions)
in the flat game applies since twice the original peak plus one is
at most n/d. Moving any label to the front allows every nonloop to
win after contraction. Moving an initial outside segment through its
first interaction with a proposed common tight set breaks tightness.
Thus all the flat game conditions hold. Reporting O(log n) of the
decoded boundary rows still gives positive expected payoff for a
sufficiently large constant, since errors can occur only on the
added component. The zero-error decoder guarantee above is for the
original support.

## Certainty costs more on the enlarged support

In fact, on **every original order** a zero-error algorithm for the
enlarged support must spend Ω(p) = Ω(n^(1/6)) comparisons before
certifying even one membership bit. A small transcript cannot rule
out either answer, regardless of the prior mass of the alternatives.

Let T contain all endpoints of comparisons so far and the proposed
label, so |T| ≤ 2c+1. Move T to the front, or move it to the back,
preserving the relative orders on T and on its complement. Both
orders give the same transcript. If |T| is below the girth then all
of T win at the front. If it is below the cogirth then all of T lose
at the back, since the complement spans. Both new orders have peak
surplus at most the original peak plus |T|. Indeed a new prefix
ending at an unmoved label differs from the corresponding old
prefix only within T, and changing one label changes surplus by
one. Prefixes wholly in the front T, or missing only a suffix of
the back T, are within |T| of an endpoint of surplus zero.
Thus for c below a small constant times p both alternatives have
positive mass. For a Las Vegas algorithm fix a tape correct on the
entire finite support, an event of probability one.

This distinction is relevant to using small local groups. A positive
expected score tolerates rare errors, while certifying the same batch
can require many more comparisons. Neither lower bound prevents
linear total comparisons when the work is shared.

## Evidence

[Lean](../../LinearMatroid/TorusReports.lean) proves the parabola score
gap without wrap and the truncated binary-tree charge (2) for integer
masses after clearing denominators. The construction, fair-coin
conditioning and application to the report game are written proofs.
The [test](../../scripts/check_torus_reports.py) performs binary greedy
elimination, checks the second basis, event frequencies and recovers
the hidden parameters for all directions and offsets at p = 2,4,
with one random coin vector per setting.
