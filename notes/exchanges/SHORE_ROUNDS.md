# Find the deadlines that matter

[Selective deadlines](SHORE_VARIATION.md) give total prediction error
at most 2m across all updates in one direction. Forcing all labels
with the same prerequisite set can instead cost Ω(m^{3/2}) in error.

Let W of size m > 0 cover all possible exchanges under a public
comparison order P, with C its complement. Minimise with public tie
breaking. Write U(x) for the strict W predecessors of x and v for
the greedy basis of any public P-extension. Only comparisons count.

**Result.** An adaptive version of [shared deadlines](SHORE_ANCHORS.md)
avoids the pair-sorting obstruction there. In each pass a single
projection on W reveals at most 2m outside labels that can be first
in the way at **any** still possible W prefix. Use at most 2m set
maxima to resolve them all. Every label with the same prerequisite
set benefits, even on other branches of P.

Here is one structural bound on the number of updates. At an ideal I
of W call x in C live if it is a forecast loser that raises rank
at some P-ideal with W part I where x is available. Let d be the
maximum, over I, of the length of a P-chain of such labels with
strictly increasing U sets, each without a known greatest member
and nonempty. Take the analogous parameter in reversed dual order
with complemented forecast and use the larger of the two.

With L(m) = (1+log* m) log₂(2+2 log* m), exact optimisation takes
expected

    O((1+d) m L(m))

comparisons on every input. In particular this allows arbitrary
height, including outside labels between cover labels, when in
each direction only boundedly many distinct nontrivial prerequisite
sets occur along any one live chain. Different chains can use
completely different sets. One can also use the [static bound](SHORE_ANCHORS.md)
or [two extreme orders](FREE_SHORE.md) whenever cheaper.

## A pass

Work in one direction. Maintain the strengthened order on W and
a growing family of prerequisite sets whose maxima are known.
Initially include all empty sets and all sets with a public greatest
member. For a known set D require **every** outside label y with
U(y) = D to be in a lift as soon as its W trace contains D. Since
the maximum is known, this is one implication, unconditional for
empty D. As before these are auxiliary constraints only.

Minimise rank minus the fixed forecast v over the allowed lifts,
compute its greedy increments on W and strengthen the W order to
the resulting tight-trace order Q, as in
[the projection argument](SHORE_ANCHORS.md#2-one-answer-on-the-cover).
Keep all earlier relations. Every true W prefix survives. For each
Q-ideal I write T(I) for its greatest tight lift and E(I) for its
largest P-lift, namely I together with all x in C with U(x) ⊆ I.
These tables are public after this solve.

Call y exposed if it is outside W and available just after T(I) for
some I. Inserting it respects every deadline since it adds no W
label. Greatestness forces a strict slack increase, so y is a
forecast loser and raises rank. Its prerequisite set is still
unknown to the deadline system.

**At most 2m distinct labels are exposed.** Take the auxiliary
basis B saturating every tight lift. At most m exposed labels can
belong to B by dot matching against v. For any other exposed y take
a witnessing I. Choose a maximal W prerequisite of y in the tight
lattice outside I, meaning a Q-maximal w of the trace of its least
tight lift outside I. Let J be W minus the weak Q-upset of w. Then
I ⊆ J, y is absent from T(J) and present in T(J+w). It is still
available after T(J), since T(I) ⊆ T(J). This replaces the entire
Hasse edge condition in the [common pivot proof](SHORE_ANCHORS.md#3-charge-each-possible-new-winner).
It raises rank there by greatestness and has a losing context inside
T(J+w) by saturation. Thus y is live before w and spanned afterwards
at the common ideal T(J) enlarged by w's P-predecessors. Two labels
charging w would be a forbidden exchange. This accounts for the
other m labels.

If any labels are exposed, find the maxima of their distinct
prerequisite sets in one batch and repeat. This costs expected O(m)
for the batch and O(m L(m)) for the projection. Retain the owner
comparisons. One may include further known maxima at any time.

## Why a long run forces a chain

Fix any trace I surviving a sequence of passes. The greatest lifts
at I only grow. Indeed for old and new greatest minimisers A,B,
their intersection satisfies the old constraints and their union
satisfies the new ones. Submodularity of the same slack function
at both passes makes the union a new minimiser. The extra comparisons
inside W have no effect at a fixed surviving trace.

Suppose x belongs to E(I) but is missing after t updates. Work
backwards one update. In the previous lift it was missing too.
Take a first missing label y at or below x in P. All W predecessors
are present, so y is an exposed outside label live at I. Its
deadline was added, putting **every** label of E(I) with U set
equal to U(y) in the next lift. Hence y is strictly below x and
U(y) is strictly contained in U(x). Continue backwards with y.
If update t+1 is needed, start with x itself exposed at that pass.
This yields t+1 live labels at the same I with strictly increasing
nontrivial sets. Thus there are at most d updates.

In fact at any I there are at most m−|I| live labels. From the
downclosure of I in P, scan the remaining labels of E(I) in public
topological order before proceeding further. Every live label is
in that scanned part because it is available in some context with
trace I. All win together by [locality](SWAP_COMPONENTS.md#exact-final-round).
Their distinct reversed partners against v must belong to W and
must come after them, so are outside I. This gives the bound.
In a chain of length t the largest prerequisite set has at least
t+1 labels, giving 2t+1 ≤ m.

## Stopping without learning all the owners

With no exposure, T(I) = E(I) for every surviving trace, since a
first missing label would be available. Take the auxiliary basis B
of a maximal tight chain. Every true outside winner belongs to B.
Indeed at its true W prefix I the label lies in E(I). If absent
from B it would have a losing context inside this tight lift,
contradicting monotonicity. In the reversed
dual problem obtain a basis whose complement F consists of certain
outside winners when restricted to C. Both B and F are bases of
legal P-extensions in the original problem. Hence at most m outside
labels lie in B−F by [dot matching](EXCHANGE_COVER.md). Fix all
other outside bits and solve the residual minor of size at most 2m
by [ordinary optimisation](../general/FUTURE_TREES.md).

### Even the early outside decisions are determined

For a Q-extension put each outside label just after its last W
prerequisite as in [the two extreme orders](FREE_SHORE.md). Fix x
outside with nonempty U(x). Write J for the Q-downclosure of U(x),
w for its actual last member, K for the W prefix strictly before w
and I = K+w. The early decision is at W trace I. It equals the
decision at the **public** trace J, so we need no owner identity.

Indeed put A = E(J), D = E(K). Both lifts are tight, so

    r(A) + r(D) = r(A ∪ D) + r(A ∩ D)

by modularity on tight sets. Let S consist of A with x and its
strict P-successors removed. No W label of J is a successor of x
because J ⊆ I and the early order is legal. Since D omits x,
A ∩ D ⊆ S. The rank equality implies that adding D to any set
between A ∩ D and A gives the same gain, by diminishing returns
at the two endpoints. Apply this to S and S+x. Thus x has the same
marginal at S and S ∪ D, legal contexts of traces J and I. Locality
finishes the argument. For empty U(x) the early trace is empty.

## Two complementary examples

In the [pair-sorting example](SHORE_ANCHORS.md#a-sorting-obstruction-even-with-a-freely-chosen-forecast)
take the cover first in the forecast. All gates are included for
free. Along each remaining chain the pair shares a single triple,
so d ≤ 1. In fact, after the gates the projected rank on W, up
to a modular term and constant, is uniform rank five. The projection
identifies the five cheapest cover labels. At most one triple per
exposed pair needs attention and each exposed triple lies among
these five (a prefix containing a dearer member already spans).
No sorting of the data is required on any input.

Conversely take uniform rank m = 2t+1, W a basis, and an outside
chain x₁ through xₜ, with U(xᵢ) the first i+1 members of a public
listing of W. Use the cover first in the forecast and that listing
as the true W order. At its prefix of length t+1 the lift after j
updates consists of this prefix and the first j outsiders, as each
further insertion raises rank. At any other prefix where a missing
outsider could enter for free by saturation, all its eligible
successors can enter for free too. Thus only the next chain member
is exposed in each pass, and the basic rule uses t updates. The
static method handles all t sets in one batch. This rules out a
constant pass bound for the basic rule alone.

## Checks

[Lean](../../LinearMatroid/ShoreRounds.lean) checks minimiser growth,
the first missing predecessor and the backwards chain argument
given the per-pass exposure and deadline properties. The projection,
matching and complexity arguments remain written proofs.
The [checker](../../scripts/check_shore_rounds.py) uses finite rank
tables on seeded binary and uniform examples and two explicit
chains. It tests 2,552 cover orders, including 408 with two updates.
