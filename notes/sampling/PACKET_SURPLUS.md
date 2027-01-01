# A Karger sample priced by joint mistakes and the first users of evidence

Let M have n labels with distinct priorities, cheap first. After
any comparisons choose m targets D to predict as losers. For each
target x give a set R(x) of labels known to be cheaper. They may
overlap arbitrarily and include other targets. All choices precede
the fresh sample. All structural computation is free.

Write b for the length of a longest sequence of distinct targets in
which each new x raises rank over its own R(x), the preceding targets
and their R sets. With all transitive predecessors this is exactly
the [maximum number of simultaneous target winners](../certificates/JOINT_PRICE.md).
Even if every target could win on its own, b can be small.

Take independent rate-p target coins, for a fixed 0 < p < 1. Each
sampled target requests its packet R(x)+x. Assign each requested
label to the cheapest sampled target asking for it. Set aside the
h largest resulting bundles, where h log₂(2+h) = O(n). Write U
for the number of labels in the **other** bundles. For any fixed
ε > 0, in expected O(n) comparisons and one exact recursive solve
of size Q, we can certify L actual losers among the targets with

    E[L − Q] ≥ m − b/p − (1+ε) E U.                         (1)

All expectations are on each fixed input. We can count U after
discarding all forced decisions as described below. The same result
holds for winners by reversing prices and dualising.

**Consequence for the general problem.** A linear expected surplus
in (1) suffices, on every instance, with linear expected preparation.
Recurse on the paid solve and on the original problem after deleting
the certified losers. Generate the recursion first with correct
answers. Expected total size contracts geometrically, proving almost
sure termination and linear expected comparisons. An equal-size
child is allowed occasionally. By the [two-basis reduction](../projections/PARTIAL_STEP.md)
it also suffices on two disjoint bases in a prescribed polarity,
using the reversed dual to make the rejections lift as winners.
The expected-volume argument below handles larger padded calls.

For instance with p = 1/2 and m a positive fraction of n it
suffices to have, in expectation,

    b ≤ (1/4 − δ)m,       U ≤ (1/2 + δ)m

for fixed δ > 0. This uses joint error, without asking for a
[named retained set](../adaptive-tests/THIN_RESTRICTION.md). There is
an extra condition on the cost of the sampled evidence. The theorem
provides no such preparation for arbitrary matroids.

## The sample identity

For a sample S and target x put

    P_x = R(x) ∪ ⋃ {R(y)+y : y ∈ S cheaper than x}.

Keep x if it raises rank over P_x. This test ignores x's own coin.
All of P_x precedes x, so every failure certifies an actual loser.
Write K(S) for the kept targets. Then

    p E|K(S)| = E|S ∩ K(S)| ≤ b.                              (2)

Indeed the sampled successes in cheap order give a legal sequence.
Dropping packets of failed keys can only help the remaining rank
tests. One can always use the actual middle expectation in (2)
instead of b. The identity is indifferent to the amount of overlap.

In particular one can use the [row contraction](../adaptive-tests/ROW_CONTRACTION.md)
prerequisites of any equal-rank relaxation, taking **all** outsiders
as targets. In this application targets and prerequisites are
disjoint. For the sampled targets the right hand count in (2)
is exactly the number of target gains when each prerequisite is
delayed until just before its first sampled user. This gives a
sampled alternative to learning an order of row maxima.

## How to buy the evidence

Imagine ordering the sampled packets by key with the target last
inside its packet. Repeated appearances of a label act as parallel
copies. A [batch of minima](../../THEORY.md#verification-and-sampling)
finds each label's first user in expected O(n) comparisons. Erase
all later copies. This preserves the span after every whole packet.
A sampled target is still present in its own packet since every
other user must be dearer. Its bit in this scan is its test in (2).

Within bundles the order of prerequisite labels is arbitrary and
public. One can contract and delete any forced winners and losers
of this **auxiliary** scan. For example, for a bundle C with
exterior V in the compressed scan, try C alone and then with V
contracted. Winners of the second and losers of the first are
forced by diminishing returns. The remaining count in C is

    r(C) + r(V) − r(C ∪ V).

Use ranks on the union of sampled packets. The same calculation
can use known earlier and later bundles. Alternatively enumerate
all feasible key orders and remove every constant bit. These
decisions need not be global decisions on the original input.
Fixing them preserves the rest of the scan by optimality on a minor.

Now sort the keys of h chosen bundles of the residual problem.
Their occurrences form one sorted chain, even if interleaved with
all remaining bundles. By [chain sandwich](../entropy/CHAIN_SANDWICH.md)
at most εU chain labels remain after O_ε(U) comparisons, giving
one ordinary minor on at most (1+ε)U labels. Repeated keys inside
this call are simulated by indices for ties and at most one true
comparison for every other comparison. Restore the fixed decisions.
This establishes the recursive cost without an assumption that
each key has few occurrences.

**Padding detail.** All certified rejections in the reversed dual
lift to real winners of the padded problem because the original
labels span and the dummy copies were placed last before reversing.
If the padded rank is q ≥ n/4, q ≤ n, a surplus δq gives expected
child volume at most n−δq, even when an individual paid child
exceeds n. This argument uses the hypothesis at **all** sizes.
No pointwise child-size restriction is needed.

## Recover all tests with no more calls

For an unsampled x insert its **whole original packet**, including
any already represented labels, as parallel copies if needed.
Compute its decisions against the cheaper part of the purchased
basis. This part spans the earlier sample packets. The last test
is exactly the one in (2).

For completeness, let F be the purchased basis and F_A its portion
on sampled keys A. For an unsampled packet C use

    g_C(A) = r(C ∪ (F − F_A)) − |F − F_A|.

Subtract g_C(∅) for a normalised monotone submodular function.
The [occurrence filter](../batches/OCCURRENCE_FILTER.md) finds for
each C a subset of the heavier sampled keys achieving the full
value on those keys. The winning subset of C only grows on deleting
more keys, so equality of counts determines all its bits. The
expected additional bill is O(n) plus the expected sum of g_C on
the heavier sampled keys. Indeed a packet's inserted win count
ignores its own coin. Over included packets the total is at most
n, so over omitted packets the expected total is at most (1−p)n/p.
This works even for quadratically many incidences. It finishes (1).

## A family with expensive evidence and no short individual proof

Use two disjoint bases Y,D of size m = q²+q+1 for a prime q.
The matroid can be arbitrary subject to these bases. Identify D with the lines of the
projective plane over the q-element field. Identify Y with its
points. Designate floor(4m/5) points active. Each line has as
prerequisites its incident active points. Assume the comparisons
hold. One batch of set maxima and a check per line verifies this
promise in expected O(m) comparisons. Only the stated incidences
are used as the initial order here.

Put h = ceil(q^(3/2)). Any h lines miss O(q^(3/2)) points. Indeed
count incidences at points. The counts sum to h(q+1) and their
squares sum to h(q+1)+h(h−1), since every two lines meet once.
Cauchy gives at least h(q+1)²/(q+h) covered points. These plane
facts also follow directly by taking the one- and two-dimensional
subspaces of a three-dimensional vector space.

After h steps of any legal sequence the accumulated prerequisites
have rank at least 4m/5−o(m). Thus b ≤ m/5+o(m). For any sample,
all but o(m) requested source labels belong to its first h bundles,
or all bundles if fewer were sampled. Keeping the h largest works
at least as well. Thus U ≤ |S|+o(m) even before the forced tests.
With a fair sample the expected surplus is at least m/10−o(m)
minus εm/2. The uncompressed sample contains (13/10+o(1))m labels
in expectation, exceeding the entire target count.

Even on the uniform matroid each target initially has both outcomes
possible. To prove a loss requires Ω(q) additional comparisons in
the worst case of a losing target, even allowing arbitrary endpoints.
Indeed in the augmented order any predecessor of x lies in the old
downset of x or of a tail of a new comparison, by taking the first
new edge on its path to x. Each old downset has size at most q+2.
A certified loss needs at least m predecessors since the other labels can follow the target. This lower bound concerns
the stated partial order alone. The transcript of an implementation
checking the promise can be stronger.

For comparison the ordinary independent restriction filter on the
whole two-base matroid has no positive expected surplus at any
fixed rate p. The sampled first basis contributes expected pm rank.
Conditioned on it the second basis still spans the contraction, so
its sample contributes at least p(m−pm) more in expectation. Thus
the ordinary kept count is at least (2−p)m in expectation, leaving
at most pm rejections for 2pm paid labels. This is a comparison of
the two accounting rules only.

## Checks

[Lean](../../LinearMatroid/PacketSurplus.lean) proves safety, the
sampled run construction and the finite fair-mask bound from the rank
axioms. The general-rate identity, sample implementation, recursive
accounting and example are written proofs. [Enumeration](../../scripts/check_packet_surplus.py)
checks 9,600 masks on binary and Vámos inputs, including target
overlap, compression to first users and use of the purchased basis.
