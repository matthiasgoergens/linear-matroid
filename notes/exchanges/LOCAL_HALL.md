# Which winners actually need delaying?

[Adjacent swaps](HALL_SWITCH.md) narrow the required arcs further and let different groups use separate orders.

Use the [one-sided Hall problem](HALL_DELAY.md) with public order P,
first basis G and its answer order A, and second order p with basis H.
For S ⊆ G−H put T = G−S. Count as neighbours of S the distinct x in H
for which some y in S precedes x in A, follows x in p and can exchange
with x under P. A possible exchange means that after some P-ideal
both labels are available and become parallel nonloops.

## A cycle test

Choose D ⊆ S. Start with A. For every y in D and t in T incomparable
in A that can exchange under P, add the arc t → y.

**If this digraph is acyclic, then |N(S)| ≥ |D|.** Thus, if we can
always omit at most δ rows to achieve acyclicity, Hall's theorem with
δ dummy partners gives a matching missing at most δ winners. The
[prediction argument](HALL_DELAY.md#skipping-difficult-comparisons)
then uses this smaller defect unchanged.

Equivalently, a failure requires a cycle alternating between forced
paths y → t and added arcs t → y′. To see this, compress runs of
original arcs using transitivity. A single added arc cannot close a
cycle. This is only a necessary condition for failure.

## Why the extra arcs suffice

Use any topological order q of the digraph. For each y in D the
[dot matching](EXCHANGE_COVER.md) gives a distinct x in H earlier
than y in p and later in q. They are available parallel nonloops over

    I = (strict p-prefix of x) ∪ (strict q-prefix of y).

If y precedes x in A, count x immediately. Otherwise x cannot be in
G, since then it would be in T and the added arc would put it before
y. Scan the strict A-predecessors of x in an A-extension putting x
as early as possible, adjoining them to I. As in the original proof,
x must lose its rank gain. The trigger z belongs to G, follows x in
p and follows y in q. Just before the trigger, over the enlarged
ideal J, x and z are available parallel nonloops.

**All three labels are available parallel nonloops over J.** Indeed
y was available over I and was never scanned since it is not an
A-predecessor of x. Adding y still kills x by diminishing returns,
while x alone is still live. Thus y and z are each parallel to x.

If z were in T, it would have to follow y in A. Otherwise q either
violates A or violates the added arc z → y. But then y precedes z
and hence x in A, contrary to the case assumption. So z belongs to
S and witnesses x as a neighbour. The x labels stay distinct.

We can even test possible exchanges under the stronger public order
A ∩ p. All three orders used in the proof respect that intersection,
so both ideals and all availability claims still work. An exchange
under this stronger order is also possible under P.

## A sufficient test using rows

Write L(y) for the A-successors of y in T. For y,z in D require

    if some t in L(z) − L(y) can exchange with y, then L(y) ⊆ L(z).

This only tests nesting across possible exchanges. The original
[credit construction](HALL_DELAY.md) gives the desired order. For
an added arc t → y, each row z credited at t contains t and hence
contains L(y) by the displayed test. So every credit at t is also
present at y, and y itself supplies a strict extra credit.

## A connected graphic example

Take a cycle of length 2m+1 for m ≥ 2. Double every edge except one
edge d. Name the doubled classes {aᵢ,aᵢ′} and {cᵢ,cᵢ′} for 1 ≤ i ≤ m.
The only public requirements are aᵢ before both cᵢ and cᵢ′.
The cycle matroid is connected since any two edges lie on a common
circuit, possibly a parallel pair.

Take G to be all unprimed edges except d. Take p listing all primed
a edges, then all unprimed a edges, then the unprimed c edges, then
the rest with d last. Thus H replaces each aᵢ by aᵢ′. The first
answer order on G consists exactly of the m disjoint chains aᵢ < cᵢ.
Indeed the fundamental requirements point from unprimed edges to
their copies and from all G to d. For S = G−H the old rows are
disjoint singletons, so nesting retains just one.

Yet aᵢ cannot exchange with cⱼ for j ≠ i. Before aᵢ neither member
of the cᵢ class can occur. A circuit through aᵢ and cⱼ would need
that class to complete the cycle. Consequently there are no added
arcs for this test or any subset of S (the same missing class rules
out aᵢ exchanging with another aⱼ). All m rows survive. This
separates sufficient tests, not the actual matching sizes.

## Formal scope

[HallDelay.lean](../../LinearMatroid/HallDelay.lean) proves the
three-label rank lemma, the Hall inequality given a suitable order
(`localHall`) and the construction and inequality under local nesting
(`localNestingHall`). It uses the same answer-order hypotheses as the
original theorem. The digraph interpretation, intersection refinement,
graphic family and application of Hall's theorem are written arguments.
The unrestricted matching question remains open.
