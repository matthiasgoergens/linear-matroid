# Trading adaptive prefix queries for small matroid solves

[The selection simulation](CONDITIONAL_INTERVALS.md) pays to locate
every omitted label. For a worst-rate comparison we can **delete**
those labels instead. The query range grows from an exponential to
a tower. A converse explains why so many queries can still leave
the worst case essentially intact.

## What the oracle gives away

Use strict cheap-first orders. For 1 ≤ k ≤ N, let A(N) be the
largest optimal worst-input expected comparison rate per label
for exact minimum bases through size N. Define B(N,k) the same way
with these gifts on every input of size n ≤ N.

* Give the sets in k consecutive buckets of sizes differing by at
  most one, with positions fixed publicly. Empty buckets are allowed.
* Allow k adaptive queries in expectation on each input. A query
  specifies any increasing Boolean predicate on sets, false on the
  empty set and true on the ground set. Return the label at which
  it first becomes true along the weight order, and the sets of all
  earlier and all later labels.

The predicate can use all previous information. Evaluating it on
a known set uses no weight comparisons. Examples include the j-th
cheapest member of S, the first time a given subset reaches rank j,
and the first prefix whose closure contains a given nonloop.
In particular for a nonloop noncoloop x ask when the prefix
**minus x** spans x. This reveals the exchange threshold of x
and decides its membership. Both choices of polarity are available
by complementing sets and negating the predicate.

Put a = ceil(log₂(2k+1)). Then with absolute constants

    1 + A(N) = Θ(1 + B(N,k) + A(a)).                          (1)

For a > N the extra A(a) is bounded since this only occurs at
small N. The upper bound on A also works for the weaker oracle
giving only the initial buckets. In fact it suffices that the
augmented solver make at most (0.1735−γ)n expected membership
errors on every order for any fixed γ > 0, with constants depending
on γ.

By the [general bound](../general/FUTURE_TREES.md), if A(N) diverges
then B(N,k) has order A(N) even for

    log* k ≤ c A(N) / log₂(2 + A(N))

for a sufficiently small absolute c. The sharper criterion is just
that A(a) be a sufficiently small fraction of A(N). This compares
worst rates through a ceiling. The solver we call may receive a
different matroid and a different number of labels.

## Delete the missing addresses

Take the [local record](../prediction/LOCAL_RECORD.md) through N,
of size n and reciprocal price R comparable to A(N). Every predictor
on it pays at least d n in expected bit errors plus comparisons/R,
where d = 0.1735. We can assume

    max(1,A(a)) ≤ R/40,

since otherwise (1)'s upper bound already follows. Also n > a
since dR ≤ A(n).

Set s = min(k, floor(n/a)). Draw s independent uniform labels with
replacement and sort the distinct sample. This costs O(n) since
s log₂(2s) ≤ n. Apply [direct gap search](DIRECT_GAPS.md) with at
most 2s+1 buckets. In O(n) expected comparisons we get exact
addresses except for a named set Z with E |Z| = O(n/R).

Delete Z and work on the restriction. Predict zero on Z. Compared
with exact prediction on the restriction this costs at most 2|Z|
errors on the original input. Every surviving old winner still
wins, and at most one new winner can enter per deletion. This holds
for transcript-dependent deletions. If fewer than n/2 survive,
we may simply predict zero everywhere for the same error allowance.

### After deletions, even the prescribed cuts can move

Let m ≥ n/2 survive. We know their ordered sets in the sample gaps
and singleton buckets. For any actual original gap of size g the
live part has size at most g. With the sum over original gaps,

    E Σ g² ≤ 2n²/(s+1).                                      (2)

Indeed sum the size of the gap containing each input position,
using zero for a sampled position. To each side, counting from
that position, the probability the first j positions exist and
are all missed is at most (1−j/n)^s. Sum by the integral bound.
No conditioning on the omissions is needed.

In the live order put cuts at positions spaced at least n/(4s)
apart. Even if the gaps hit by the cuts depend on Z, a gap of
original size g contains at most 1+4sg/n such interior cuts.
Use linear selection separately for each one on the live part
of its gap. The total expected bill is O(n) by (2). Comparisons
with deleted pivots used to construct the grid are legitimate.
The solver on the restriction gets only its promised information.

* If s < k, cut every a live positions. The spacing works since
  s = floor(n/a) ≥ n/(2a). Solve each slice by an ordinary exact
  algorithm at rate A(a). Greedy on a slice contracts all earlier
  labels, so the answers concatenate exactly.
* If s = k, make the prescribed balanced buckets. Their minimum
  size is at least n/(4k) since m ≥ n/2 and n ≥ ak ≥ 2k.
  Run the augmented solver with fresh randomness. Evaluate each
  predicate at bucket boundaries to find its transition bucket.
  Inside it select the median and evaluate at the prefix just
  before and just after it. Either this is the transition or the
  remaining search size at least halves. Thus the query costs
  O(ceil(m/k)) comparisons, including the full partition around
  the transition. Even adaptive queries cost O(n) in expectation
  altogether.

Consequently, writing e for the allowed error fraction of the
augmented solver, the original record implies

    d ≤ e + O(1/R) + max(A(a), B(N,k))/R.

This proves the upper bound. The other direction uses monotonicity
and ignoring gifts. At k=N the oracle can solve everything for
free. The small-instance term in (1) is essential if rates diverge.

The deletion step would be invalid for a client insisting on exact
prefix answers on the **original** input. The actual-posterior
claims in CONDITIONAL_INTERVALS still use their original range.

## How much can the oracle buy on independent copies?

There is a direct lower bound, for any integer 2k ≤ L ≤ N,

    B(N,k) ≥ (1 − (2k−1)/L) A(floor(N/L)).                    (3)

Take a matroid of size m attaining the right-hand rate before
the factor, and let C be its absolute optimal cost. Choose a
hardest order distribution by finite minimax. Take L copies in
direct sum, draw independent orders and concatenate them in
public copy order. The exact answer solves all copies.

The initial k−1 dividers touch at most k−1 copy interiors. Each
prefix predicate touches just one copy. Indeed the sets at copy
boundaries are public, so the unique transition copy is known
**before** learning anything inside it from this query. The
entire reply can be computed from that copy's order.

For each target copy simulate the augmented algorithm, drawing
the other orders privately. Pay only for ordinary comparisons
internal to the target. At the first oracle touch of the target,
including an initial divider, abandon the simulation and solve
the target from scratch with fresh coins at worst expected cost C.
Without a touch use the simulated answer. This is exact on every
target input. The probability of reaching a first touch is the
one in the full experiment, even with adaptive queries. The
restart uses a worst-case bound, so selection bias costs nothing.

Each simulation costs at least C on average. Sum over targets.
The pre-touch comparisons together cost at most the ordinary bill
of the full run, by coupling to it up to each first touch. The
expected number of distinct touched copies is at most 2k−1.
Thus LC ≤ ordinary bill + (2k−1)C, giving (3).

When k divides L, all initial dividers fall between copies.
The factor improves to 1−k/L. In particular for any integer t ≥ 2
with tk ≤ N,

    B(N,k) ≥ (1−1/t) A(floor(N/(tk))).

Conversely the free balanced buckets give B(N,k) ≤ A(ceil(N/k))
by independent slice solves. Taking L = 2k shows that up to
constant factors and additive constants the model has precisely
the rate at size ceil(N/k). Indeed that size can be cut into at
most four pieces of size floor(N/(2k)) by linear selection if
N ≥ 2k, and is bounded otherwise.

## Even high connectivity and an almost uniform rank profile suffice

Here is a version where the solver can make errors. Fix an integer
D ≥ 4. Write H = 2(D+4), and suppose N ≥ Hk. Restrict the augmented
problem to the following promises on inputs of size v ≤ N.

* The matroid is self-dual and supplied with two disjoint bases
  partitioning its labels.
* Each cut X has connectivity at least min(4v/H, |X|, v−|X|).
* Every actual weight prefix P has 0 ≤ 2r(P)−|P| ≤ 5v/H.
* A uniform random half fails to be a basis with probability at
  most Dk exp(−2v/H²).

Let F be the best worst-case expected ordinary comparison rate
through N for prediction with at most e v expected wrong bits on
each such order, still with the k free queries and initial grid.
For fixed e < d choose D sufficiently large depending on e. Then

    1 + F = Θ_e(1 + A(ceil(N/k))).                             (4)

The upper bound follows from the balanced buckets. For the lower
bound use a local record of size m through floor(N/(Hk)), with
reciprocal price R. If this ceiling is one, the desired bound
including the additive constant follows by sorting constant sizes.

Use [shared padding](../structure/SHARED_PADDING.md) with Dk packets
of size 2m and **4km** labels at each end. Each packet consists
of the record matroid and its dual. Use independent record draws
for all 2Dk copies, reversing the order on dual copies. The matroid
is unchanged by making the draws independent. The free product
makes greedy on the prescribed concatenation answer each copy
separately, complementing the reversed dual bits.

For clarity, v = Hkm. The padding connectivity lemma applies to
the whole middle product, and during a packet the prefix excess
lies between 4km−m and 4km+m. For a half-set the sufficient test
of SHARED_PADDING requires unused prefix rank at least m before
each packet. Its mean slack in the corresponding size test is
2km−m ≥ km. Thus splitting every packet and end factor evenly
gives the supplied bases, and the same sampling bound with
deviation km gives the stated failure probability.

All free grid cuts fall between copies, since v/k = Hm and all
copy boundaries are on the same m-spaced grid starting at zero.
Each prefix query can still touch at most one middle copy.
Simulate on each target as above, but at first touch just guess
all its bits arbitrarily. This costs at most m extra errors for
that copy. Summing the record inequalities, with C the total
expected ordinary comparisons, yields

    d · 2Dkm ≤ e Hkm + km + C/R.

Thus F ≥ R (2Dd − eH − 1)/H, positive in units of R for the
chosen D. For example at e = 1/8 and D = 32 this gives F ≥ R/66.
The record price controls A(floor(N/(Hk))). Cutting
any size up to ceil(N/k) into at most 2H such smaller pieces
by linear selection proves (4).

Consequently (1) also holds with F in place of B, with constants
depending on e. For N < Hk, take F zero if the promise is empty.
The balanced-bucket upper bound on B is then bounded by a constant
depending on D, and F too is bounded. The reduction lets us focus
on highly connected instances with a great deal of free prefix
information. It also explains why high connectivity alone cannot
rule out independently hard smaller problems inside the order.

[Lean](../../LinearMatroid/PrefixOracle.lean) proves the Hamming
transfer for arbitrary deletions from the rank interface, prefix
localisation, the median-path bound and the restart arithmetic,
including the one-eighth example.
The probabilistic simulation and the independent-copy argument
are written proofs.
