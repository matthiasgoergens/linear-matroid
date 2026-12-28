# How much helper rank does one bit cost?

Use minimum bases and a strict order, cheapest first. Suppose we only
want membership of x. Could we compute a much smaller [greedy
vector](../packets/VIRTUAL_PACKETS.md) and decode this bit from it?

* With no comparisons known, the least possible helper rank is exactly
  the rank of x's component, for x neither a loop nor a coloop.
* Known comparisons can reduce this to one even if every label is
  still undecided and the possible-exchange graph is connected.
  There is an exact test for when rank one suffices.

These statements concern the rank of a normalised monotone integer
submodular helper g. Its output records the increment of each label
on arrival, indexed by label, with the order forgotten. The decoder
knows the public data, including all prior comparisons. **This is
no comparison lower bound.** For example, selection solves uniform
matroids in linear comparisons despite the first result.

## A pointwise obstruction

Request any set X of membership bits. Say x and y pivot at A if
they are distinct, x increases rank over A but fails to increase
rank over A+y. This condition is symmetric by the unit rank axiom.
Swapping x and y immediately after A changes both bits. For a legal
swap with x requested, the helper increment of x must strictly
decrease from A to A+y. Otherwise the y increment also agrees by
telescoping and the entire vector is unchanged. Hence both labels
have positive helper increment over A.

For now allow all orders. Let W be all endpoints of pivots with at
least one requested endpoint. Then

    g(S) ≥ r(S)     for every S ⊆ W.

In circuit terminology two distinct labels pivot somewhere exactly
when they share a circuit. Remove both from a common circuit for
one direction. For the other, extend a basis of A by y and take
the fundamental circuit of x, which has to contain y. Thus W is
the union of the nonsingleton components meeting X. Taking the rank
of the restriction to W as helper (ignore all other elements)
attains the bound on every such S. Components optimise independently
and singleton answers are fixed.

### Why the charge can be made last

Here is the key fact. Let S be independent, x outside S, and suppose
some z in S pivots with x at T. Then some y in S can pivot with x
**after every other member of S has arrived**. Its partner x stays
the same, but y may differ from z.

Start from S and greedily extend it using T. Write D for the added
labels. Now x is spanned by S ∪ D, since it was spanned by T+z.
It is still free over D since it was free over T. Starting from D,
add S until the first y that spans x. At this point y is spanned
if x comes first. This dependence persists when we add the rest
of S except y. Without x, y is still free by independence of S ∪ D.
This gives the promised pivot at (S−y) ∪ D.

### Proof of the bound

Take an inclusion-minimal deficient S. Removing any y drops r by
one and leaves g unchanged, by minimality, monotonicity and
integrality. Thus S is independent. No y in S can take part in
a required pivot after S−y, by diminishing returns for g.

Pick z in S and a requested endpoint x of a pivot incident to z.
If x is outside S, the preceding fact contradicts this prohibition.
If x is in S, start at S−x, where x is free. Add all remaining
labels except x. At the end x is spanned since it has a pivot.
The first step spanning it gives the same contradiction.

The result also applies inside **any freely permutable consecutive
block** of legal orders. Fix everything before and after the block,
contract the prefix and delete the suffix. Apply the theorem to the
helper increment above that prefix. Such bounds add for disjoint
blocks along one order. In particular, if x's incomparable labels
form an antichain, contract its predecessors and delete its successors.
The rank of x's nonsingleton component in this minor is the exact
answer. All permutations of the middle block are possible, and
the same minor decides x even on orders interleaving the three parts
because the set before x always contains all its predecessors.

## When one minimum suffices

Now allow any known partial order P. Fix a variable x. Contract its
strict predecessors and delete its strict successors. Write Y for
the incomparable labels. Possible sets of Y before x are precisely
the ideals of P restricted to Y. Indeed, place all predecessors first,
then the ideal, then x, the rest of Y and finally the successors.
Call an ideal losing if it spans x in the minor.

**Criterion.** A rank-one helper suffices exactly when every
inclusion-minimal losing ideal has a unique maximal element.

For necessity take any minimal losing ideal I. For every maximal y
of I, the swap of y and x just after the predecessors and I−y
flips x. Thus y has positive helper increment even after all other
members of I. List these maxima in any order. Each contributes at
least one by diminishing returns. In fact the number of maxima is
a lower bound on helper rank at every rank.

For sufficiency collect the unique maxima in C. Each minimal losing
ideal is the principal ideal of its maximum. Hence a legal prefix
loses exactly when it meets C. Take the rank-one uniform helper on
C ∪ {x}, ignoring all other labels. Its winner is x exactly when
x wins in the original matroid. Equivalently one may construct C
by testing which principal ideals lose and check whether Y minus
their generators still wins. Here the set of generators means
**all** y with losing principal ideal, an upward closed set.

The reverse-order dual gives a second test using a maximum. We may
choose independently for each label. Batch all successful tests in
each direction by [spanning heavier neighbours](../batches/SPAN_BATCH.md) with
one hit function per centre, reversing weights for minima. The
sum of realised ranks is at most the number of centres, giving
expected O(n) comparisons on every input. If a preparation costing
expected O(n) comparisons makes a constant fraction pass either test
or become fixed, contract winners, delete losers and repeat on the
minor. Finding such a preparation in general remains open.

### A connected example

Take uniform rank r ≥ 2 on x, r−1 anchors and r+1 outsiders.
Only the anchors are known to precede x. Now x wins exactly when
it beats every outsider. Its helper rank fell from r to one.
Yet the outsiders can occupy the first r positions in any order,
so even the freely permutable block bound forces rank r for the
full answer. Each anchor can swap with any outsider at the cutoff
while x waits, and each outsider can swap with x after the anchors.
All labels remain variable in one exchange component.

## Formal scope

[OneBitRank.lean](../../LinearMatroid/OneBitRank.lean) proves the last-pivot
lemma, pointwise domination from the required increment inequalities,
the form of a rank-one increment, and the simultaneous charge for
essential labels. It also proves that the principal-ideal test detects
exactly the predicates expressible by a hit set. The circuit interpretation, passage to legal blocks,
unique-maximum interpretation and batching reduction above are written arguments.
