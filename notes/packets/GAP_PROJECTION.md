# Subtract the winners already found in the gaps

[Propagation of collisions](../projections/COLLISION_WAVE.md) bounds the cost of joint projections by repeated nominations and the spread to hidden groups by their total overlap per round.

[Gap capacity](GAP_CAPACITY.md) charges replacements even when we
can already tell who wins them. We can learn the local outcomes in
one batch, including for keys with many labels. This changes the
sufficient condition to a bound on repeated winners. It also lets
the proof choose which certified winners to charge, after seeing
the remaining replacements.

## The test

Use the one-sided cutoff hypothesis, parameters and short gaps of
[gap capacity](GAP_CAPACITY.md#at-one-node). There are n labels,
m keys, g original blocks with degree at most d, and at most e
cutoff errors in any legal label order. Write b = N/m, l for the
window length, D = 2dl+1 and g' for the number of pieces. Here we
**compute** the common reference basis W by one extra recursive
call on the early placement of the compulsory set A. The other
steps of the preparation still cost expected O(m log₂(2+b))
comparisons.

For each gap let Q consist of its W labels. Contract W − Q
and run greedy in the **actual** order on everything left,
including Q. Write F_Q for the answer of size |Q|. Define

    C = (⋃_Q F_Q) − W,       V = W − ⋃_Q F_Q.

Every F_Q is a subset of the actual basis G. The contraction
added predecessors to each test and retained all actual predecessors
either contracted or scanned. A win survives their removal.
The same holds for every order respecting the logged comparisons.
Thus C consists of certain incoming winners, and W − G ⊆ V.
These are the usual [projection wins](../projections/POOL_CUTS.md).

We can also include extra tests of the same form in the union,
for example projecting a collection of nearby gaps together.
All estimates below hold with that larger union.

**Cost.** Each gap is contained in a piece of size at most
s = ceil(d b l/δ) and Σ_Q |Q| ≤ dn. The sum of squared ranks
is at most sdn. For each projection use rank on unions of whole
keys as a submodular function. The [batched positive jumps](../batches/SPAN_BATCH.md#a-tool-for-small-budgets)
cost expected O(m log₂(2+sdn/m)) comparisons. The ordered jumps
give F_Q by scanning the corresponding bundles internally. Omitted
keys have no gain and change no later span. This proves the stated
local cost, also with extra projections of total squared rank at
most m times a fixed polynomial in b.

## A computable bound on unseen gains

For each piece i take the maximum of |V ∩ Q| over its gaps, with
zero for an empty list, and set

    J = Σ_i max_{Q in i} |V ∩ Q| − |C|.

Keep the sign of J for the finite bound. Then

    |(G − W) − C| ≤ J + 2D d e.                               (1)

Indeed apply the [subset inequality](GAP_CAPACITY.md#charge-any-subset-of-the-losses)
to W − G. Its size is |G − W|, and C is already contained in
G − W. Only the largest remaining loss in each piece counts.
The sign can be negative when the cutoff allowance is used.

For an interpretation using just repetitions, choose one maximising
gap in each nonempty piece. Each such gap satisfies

    |V ∩ Q| ≤ |Q − F_Q| = |F_Q − W|.

Thus J is at most the number of extra copies among the chosen
outsider lists F_Q − W. Each distinct label gets one free copy,
even if it occurs in several pieces. Winners found elsewhere in
the batch can lower J further. This estimate differs from summing
the duplicate count over every gap. It uses the donor argument to
pay for only one gap per piece even when many gaps report changes.

## Choosing a subset of the credits

There is a stronger bound for the number of **keys** carrying
unseen gains. It includes the old capacity bound and (1).

Let p be any remaining key order agreeing on A. Let Y be any
set outside W ∪ C with at most one label per key. We may exclude
certified losers. For any B ⊆ C and gap Q solve the projection in
order p with only the outsiders B ∪ Y available. Write u_Q for
the number of outsiders selected in this restricted test. Set

    j(p,Y,B) = Σ_i max_{Q in i} min(|V ∩ Q|, u_Q) − |B|,
    J* = max_{p,Y} min_{B ⊆ C} j(p,Y,B).

These are unweighted finite searches over hypothetical orders.
The algorithm need never perform them. Enlarging the order menu
to ignore agreement on A is safe for this upper bound.

For every remaining G we have

    |k((G − W) − C)| ≤ J* + 2D d e.                            (2)

Choose Y to represent each key carrying an unseen gain once, using
labels in G. For **every** B ⊆ C, run ordinary greedy on W ∪ B ∪ Y
in order p. All of B ∪ Y win, as do W ∩ G. Only competitors were
deleted. Write X for the skipped W labels. Then X ⊆ W − G and

    |X| = |B| + |Y|,          |X ∩ Q| ≤ u_Q for every Q.

For the inequality, contracting W − Q preserves each loss inside
Q. The resulting local basis has size |Q|, so it takes one
outsider for each skipped Q label. Apply the subset inequality
to this same X across all pieces. Subtract |B|, minimise, then
bound by the displayed maximum. This order of choices lets the
proof omit a multiply reported winner when its presence increases
several local bills but earns only one credit.

Taking B = C gives J* ≤ J. Taking B empty bounds each u_Q by
the [old capacity](GAP_CAPACITY.md#the-other-side-via-contraction)
because its winning outsiders come from distinct keys and are
independent over W − Q. Moreover only outsiders preceding the
last Q label can contribute, since the Q labels alone span the
projection. Thus even an uncredited test can use price information.

## Exact recursion

The [first bound of gap capacity](GAP_CAPACITY.md#at-one-node)
still gives |k(W − G)| ≤ l g' + 2D d e. Every remaining answer
contains C, so two answers agreeing on A differ on at most

    2(l g' + J* + 4D d e)

keys. For any fixed κ ≥ 1 it therefore suffices to obtain
J* ≤ κ l g' in expectation at the required nodes. In particular
the computable J or the extra-copy bound can be used instead.

With H = 1 + log* n this gives, for every fixed η > 0,

    O_{d,κ,η}(n + (g+e) H^(1+η))

expected comparisons on each input. Use the [same scales](GAP_CAPACITY.md#consequence-for-exact-optimisation)
but choose λ with **4** λ^σ ≤ 1/2. The extra child is the
reference call on at most a m+1 keys with a = λ/4. Construct it
under the frozen R₀, log its comparisons, run the projections,
then take the fresh paired sample under the strengthened order,
retaining A. All remaining orders agreeing on A reproduce the
reference scan and projection answers. The paired sample is
independent of this preparation. For large H and sufficiently
small δ the expected disagreement is at most ρλm/4 with
ρ = λ/4, since (g+e) log₂(2+b) = o(m) below the stopping scale.
Each of the four children has expected size at most λm, handling
bounded sizes directly. Concavity gives the same potential
contraction. No cutoff claim is required on the local minors.

## A separation and a limitation

In the [uniform example](GAP_CAPACITY.md#why-short-gaps-alone-do-not-finish-the-argument)
one large key carries the entire reference basis of size r. With
that key in one gap and the r cheaper singletons in another block,
the capacity is r. Projecting the large gap finds every singleton.
Here J = 0. This illustrates the local test with the block kept
intact. For arbitrarily large r one can add independent fixed
labels in an extra bundle to make the allowed piece size at least
r, with the fixed labels in no block.

Now take rank 2r uniform with two separate r-label keys first
in the reference scan and 2r cheaper singleton keys in the true
order. Give each large key its own block, and put the singletons
in one known chain. These are exact prefix rules. Use the same
zero-time tie convention and anchors on the singleton chain.
With intact large gaps both projections choose the same cheapest
r singletons. We get J = r. Even the minimisation for J* cannot
remove the gap: choose Y to be the other r singleton winners.
Both restricted tests fill all r places for every B ⊆ C, so
J* = r. A single extra joint projection settles this example.
It remains open how to choose inexpensive joint tests or anchors
that control the repetitions in general.

## Verification

[GapProjection.lean](../../LinearMatroid/GapProjection.lean)
checks the global and restricted projection implications, the
skip identity, the local outsider inequality and credit arithmetic.
The menu argument, assembly across pieces and recursive cost
bound are written proofs. [Binary checks](../../scripts/check_gap_projection.py)
tested 74,928 local inequalities over 6,296 differing scans,
including every subset of the outsider credits in each example.
