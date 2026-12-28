# Adaptive selection of arbitrary ranks and bounded-circuit requests

The [earlier cut argument](BACKWARD_PROBE.md) needed a supply of
obstructions that cross the cut. For the following family of
requests we can prove this supply exists. The algorithm uses two
operations. It directly compares a likely exchange pair after
probing both endpoints. When no pair is likely, it probes the first
few labels of a cocircuit or a uniform component.

## Result

Fix a known prior on a strict order Π of n keys. A deterministic
client asks for minimum bases of arbitrary matroids on the keys,
choosing each request from earlier answers. Only these answers are
returned. The finite conversation T can be encoded by its answers.
Unused labels can be loops. Use binary entropies.

Allow a hidden two-colouring C with sides A,B drawn conditionally
on Π. For each order and each label, at most d labels including
itself may be **near**, meaning they separate from it with
conditional probability less than 1/h, h ≥ 1. Set

    J = I(Π_A ; Π_B | C).

Suppose each request is uniform of arbitrary rank, has circuits
of size at most k+1, or has cocircuits of size at most k+1,
with k ≥ 1. The choice can differ between direct summands and between requests.

**Theorem.** For fixed k,d,h the entire interaction takes

    O(n + H(T) + J)

expected comparisons. The deterministic solver is correct on
every order, uses the prior and client, and never sees C.
Unweighted computation can be expensive. There is no charge per
request or per occurrence of a label. The same proof allows a
different choice of polarity and direct decomposition after
removing all currently forced decisions.

For example, this covers adaptive minimum and maximum queries on
overlapping sets, and adaptive requests for their cheapest or
dearest subsets of any requested size without internal order.
This includes partition matroids with arbitrary capacities.
Each request can use a different partition.

Suppose a hidden Z partitions the labels into groups of size at
most b. Colour whole groups by independent fair coins. Take h = 4
and d = 2b, since near labels have conditional group-mate
probability above 1/2. The chain rule gives

    J ≤ I(Π ; Z) + I(Π_A ; Π_B | Z,C).

Indeed C is independent of Π given Z. The second term vanishes
for independent vectors of weights across groups given Z, even
with arbitrary dependence inside a group. Thus for bounded b,
linear shared information with Z and a conversation of linear
entropy, the cost is linear. The grouping need never be learnt.
This extends the [independent-keys result](ADAPTIVE_PRODUCT.md)
for these requests. For a single matroid the earlier
[cut cover](../entropy/CUT_COVER.md) already handles arbitrary
rank and circuit size under the same distributional assumptions.

## What the solver can use

Maintain all actual comparisons, including indirect consequences,
for ordinary decision making. At each iteration enumerate all
orders consistent with these comparisons, including orders of
prior mass zero. Return the current answer when it is forced.

Otherwise contract all forced winners and delete all forced
losers of the current request. On the remaining active keys
each label can both win and lose. For every consistent order
greedy on this minor returns exactly the active part of the
answer. Indeed every allowed basis completion adds the same
fixed winners, and the true optimum is an allowed completion.
Fundamental exchange edges in the minor lift to exchanges in
the original answer by adjoining those winners.

Choose a nonempty active component. For uniform components use
the rule below. Otherwise work in the orientation with short circuits. Dualise and reverse the order if necessary.
A reversed dual exchange expresses exactly the same comparison
in the original order. Deletion and contraction preserve the
circuit size bound since each minor circuit is contained in an
original circuit. Uniform minors are uniform. These reductions and all posterior calculations
are free.

Separately maintain the chain of points and raw intervals of
[paired probing](PAIRED_PROBE.md#the-algorithm). Use only individual
gap searches on this chain. Keep the chain in the original order
even when a request is dualised, reading it backwards as needed.
In particular, a direct comparison does **not** narrow the raw
intervals. This separation lets us keep one fixed graph for the
information argument. Set

    t = 4dk,    τ = 1/(4kt),    c = 2h/τ,    m = ceil(8c) + 1.

Take integer d,k. A search uses O(m) comparisons, inserting a point
on a heavy reply and strictly narrowing the interval on a light
reply of posterior probability at most 2^(−m). Update the posterior
after each search. Sort on a null history.

## Rule 1. A likely exchange

If some currently incomparable pair is an actual exchange of the
component with posterior probability at least τ, probe both
nonpoint endpoints once. Then compare the pair directly if it is
still incomparable. Go back to the decision test. The pair is
never used by this rule again. Its raw intervals initially overlap
since otherwise the known comparisons would order it.

Here and below 'actual exchange' refers to the optimum on the
hidden order. The solver calculates a probability over orders,
without knowing that optimum.

## Uniform components of any rank

A likely pair need not exist. A uniformly random minimum among
many labels is an example. The useful fact is that when Rule 1
fails, **all active labels have the same likely status**.

Write N for the active component size, r for its rank and pᵢ for
the posterior winner probability. In a uniform matroid every
winner exchanges with every loser. Fix i with a predecessors,
b successors and s = N−1−a−b incomparable labels in the public
order. When i wins, at least N−r−b incomparable labels lose.
When i loses, at least r−a incomparable labels win. Both lower
bounds are positive since i is active and they sum to s+1.
Taking expectations and using the absence of Rule 1 gives

    (s+1) min(pᵢ,1−pᵢ) ≤ pᵢ(N−r−b) + (1−pᵢ)(r−a) ≤ sτ.

Call a label high if pᵢ ≥ 1−τ and low if pᵢ ≤ τ. Every high
label must publicly precede every low one. Indeed the chance
they differ in the high label's favour is at least 1−2τ > τ,
excluding both incomparability and reverse precedence. If both
types occur, all highs are forced winners when their count is
at most r, and all lows are forced losers otherwise. This
contradicts activity.

Reverse and dualise if necessary so all labels have probability
at most τ. There are at least 1/τ labels since r ≥ 1. Take the
first t by raw lower slot and probe their nonpoints. With
probability at least 3/4 none wins. On this event any one true
winner precedes every selected label in truth but comes later
by lower slot. It is therefore inside all t raw intervals and
is near at most d labels. The expected number of probes with a
non-near exchange inside is at least 3(t−d)/4 ≥ t/2. This is
exactly the estimate used below, independently of r. Either
orientation has the same exchange comparisons on the original
keys.

## Rule 2 for short circuits. The first labels of a cheap cocircuit

Assume Rule 1 is unavailable. Write pᵢ for the posterior chance
that i wins in the current orientation. Then

    pᵢ ≤ kτ = 1/(4t)   for every active i.                       (1)

To prove this, choose any consistent order on which i loses.
Its fundamental circuit minus i is a set S of at most k labels,
all preceding i on that order. Whenever i actually wins, some
j in S can exchange with i at the true basis. Otherwise S would
lie in the hyperplane spanned by the other winners, contradicting
that S spans i. Such a pair must be publicly incomparable since
the two orders put its endpoints in opposite directions. A union
bound proves (1). This argument needs no probability mass on the
hypothetical losing order.

Now find a cocircuit Q with

    1 ≤ E |G ∩ Q| ≤ k,                                          (2)

where G is the current oriented optimum. Take any reference basis
of rank r. In its r fundamental cocircuits each basis label occurs
once and each outside label at most k times by its fundamental
circuit. Thus the total expected winner count is at most kr.
Choose a row of at most average count. Every basis meets it.

By (1) and (2), Q has at least 4t members. Select the first t by
raw lower slot in the working orientation, with open slots just
inside their intervals, points at their actual positions, and
fixed tie breaking. Call these labels U. Probe each nonpoint of U
once, in fixed order. Return to the decision test.

With probability at least 3/4 none of U wins, by (1). On this
event every i in U has an actual exchange with a winning j in Q
outside U. Indeed the fundamental circuit of i cannot meet Q just
at i, since the complement of Q is a hyperplane. This j precedes
i in truth, yet its lower slot is no earlier than i's. Thus i
is a nonpoint and j is strictly inside its raw interval. This is
still true at i's probe since only i can narrow that interval.

At most d times the number of winners in Q labels of U can be
near any such winner. The expected number of probes having a
non-near true exchange neighbour inside is therefore at least

    3t/4 − d E |G ∩ Q| ≥ t/2.                                   (3)

Every round has a probe. In particular a positive-mass history
cannot have only points in U. The finite chain search bound
ensures termination.

## Paying for the two rules

Let D be the union of the actual fundamental exchange arcs over
the whole conversation, oriented in original order. It is
determined by T. Keep just its crossing edges E in the analysis.
The decoder knows E given T,C. We **never** have to update E
when a direct comparison enters the solver's transcript.

A Rule 1 round is covered when the selected pair is an actual
crossing exchange. A Rule 2 probe is covered when an E-neighbour
is inside its interval before the probe. Let W₁,W₂ be the expected
counts of these events, and F₁,F₂ the expected round counts.
Rule 1 sees at least τF₁ true pairs in expectation. At most dn
of them are near because the pairs are distinct. For Rule 2
select a non-near witness in (3) given Π before drawing C.
The algorithm never consults the realised colours, so

    τF₁ ≤ dn + hW₁,             t F₂ ≤ 2hW₂.

Count uniform prefix batches as Rule 2 as well. Let V be the expected number of individual probes. Then

    V ≤ 2F₁ + t F₂ ≤ 2dn/τ + c(W₁ + W₂).                       (4)

Here are the details needed from the [frozen interval proof](PAIRED_PROBE.md).
A key becomes safe when its interval contains no E-neighbour,
or when it is promoted. Freeze its interval then. It owes two
possible boundary tests against earlier safe neighbours, the
largest frozen upper boundary of incoming neighbours and the
smallest frozen lower boundary of outgoing neighbours. These
bounds are valid by earlier safety. Both ends of an E-edge
cannot be safe with all obligations discharged while their
intervals overlap. The later freeze would separate them.

Thus a covered Rule 1 round probes at least one unsafe or
pending key. A covered Rule 2 probe starts unsafe. Charge a
first safety or a discharge once each per key and side. In all
other cases a light reply contains an E-neighbour or a pending
boundary. Let Z₀ count these latter charges in expectation.
No probe is charged twice, so

    W₁ + W₂ ≤ 3n + Z₀.                                          (5)

For completeness, give two private records C,T, both monotone
[tapes of insertion ranks](ADAPTIVE_CUT.md#paying-for-a-light-reply),
one flag per probe recording first safety, and their respective
colour suborders. The tapes cost O(n) bits, and the flag count
has a logarithmic length field since V is supported on at most
n(n+1) probes per run. Initial mutual information is at most
J + H(T) + O(n) + V. Every direct comparison adds at most one
bit to this potential, for at most V further bits in expectation.

At a public history the record for the probed colour determines
the reply. The information drop equals the mutual information
of reply and opposite record including C, by the entropy chain
rule. The opposite record can guess at most two light groups.
Before safety use the latest incoming and earliest outgoing
neighbours, all on the opposite side. After safety use the two
chain targets reconstructed from past flags. For a point choose
the gap immediately before it. Strict containment guarantees a
correct guess. Under independent draws the success probability
is at most 2^(1−m). Binary relative entropy pays at least m−1
bits per expected counted hit less one per probe. Hence

    8c Z₀ ≤ J + H(T) + O(n) + 3V.

Combining with (4) and (5) absorbs less than half of V. The
comparison bill is O(mV), proving the result.

## The remaining structural question

The short-circuit proof only needs a cocircuit of bounded expected winner count
whose first t members each have a short losing certificate in a
consistent order. One can search for it directly. In particular
the reference basis used in averaging need not be an attainable
optimum. What can replace this condition when both orientations
have large circuits? The uniform argument handles large counts
using complete exchange between the two sides. How much of that exchange
property suffices?

[Lean](../../LinearMatroid/CocircuitProbe.lean) checks the common
rank obstruction for both circuit tests, the slot inequality,
double counting, the uniform count and bias inequalities, the
forced-group implication, the union and prefix bounds, and final absorption.
The adaptive algorithm, matroid reductions and information argument
are written proofs.

[Bounded rank defect](DENSE_PROBE.md) answers this for requests
within a fixed additive rank error of uniform on every subset,
including paving and dual paving matroids.
