# One projection, then at most 2m maximum queries

[Essential comparisons](CELL_STARS.md) verify a proposed
answer in expected O(m) comparisons for an m-key exchange cover.
For early and late orders the verifier uses only cover keys.

[Direct exchanges](DIRECT_EXCHANGE.md) show that every changed
winner has an oppositely changed neighbour. Membership bits on
any exchange cover determine the entire optimal basis.

Minimise with public tie breaking. Let W of size m > 0 meet every
[possible exchange](SWAP_COMPONENTS.md) under a known order P, and
write C for its complement. Unweighted computation is free.

**Theorem.** After one [slack projection](PROJECTED_SHORE.md) on W,
the outside decisions of both extreme orders can be found using at
most 2m adaptive set maxima on W in each direction. No further
projected optimisation is needed. The same 2m bound applies to the
total number of prerequisite searches over **all** updates of the
[selective batch algorithm](SHORE_VARIATION.md) in one direction,
excluding its optional initial static batch.

The projection costs expected O(m L(m)) comparisons, where
L(m) = (1+log* m) log₂(2+2 log* m). After the two directions only a
minor of size at most 2m remains by [the extreme-order argument](FREE_SHORE.md).
The cost of the adaptive maxima is additional. They can require
sorting, so this is a reduction, not a linear comparison bound.

## Forecast flips

Take a public legal greedy basis v. Let U(x) be the W predecessors
of an outside x. The early order scans W in true order and inserts
each outside label immediately after its last W prerequisite, or
at the start for an empty set, with public topological ties. Use
H for its basis, fixed throughout the analysis.

Start with forecast f = v and project s(A) = r(A) − f(A) over P-ideals
with given W trace I. Compute the greedy increments of the resulting
minimum h once. Keep the strengthened W order Q whose ideals are
the tight traces. On these ideals h is modular up to a constant.
The [reverse dual](PROJECTED_SHORE.md#4-reuse-the-same-answer-for-winners)
uses the same initial answer in reverse with opposite signs. Run
the two continuations separately from that state.

Write T(I) for the greatest minimising lift at each surviving trace.
The minimising lifts are closed under unions and intersections
across traces, by submodularity and modularity of h on Q-ideals.
For each x let D(x) be the least W trace of any such lift containing
x. By taking the union with a least lift,

    x ∈ T(I)   iff   D(x) ⊆ I.

Put J(x) equal to the Q-downclosure of U(x). Call x ready if it
is absent and available at T(J(x)). If any x is absent at its
least eligible trace J(x), a P-minimal such x is ready. Indeed
all its predecessors are present there by monotonicity. A ready
label has f(x) = 0 and raises rank there, since its insertion must
strictly increase slack by greatestness.

Choose any ready x. Ask for the maximum a of D(x), nonempty since
D(x) strictly contains J(x). Retain the comparisons putting every
other member before a in Q. Now **flip f(x) to one**. The changed
minimum on each surviving trace is exactly

    h'(I) = h(I) − 1[a ∈ I].

Indeed a lift containing x receives a discount of one. Integrality
means the minimum drops exactly when an old minimiser contained x.
By the query this happens precisely when a belongs to I. This gives
the entire projected update, including all its increments, without
solving again. Compute new greatest lifts by unweighted enumeration.
The forecast need no longer be a basis. The bound uses the original
v only.

Repeat until nothing is ready. Then T(I) contains all outside
labels with U contained in I. The [early decisions](SHORE_ROUNDS.md#even-the-early-outside-decisions-are-determined)
are determined. The next lemma gives the same conclusion directly.

## Transporting the early decision

For any x let I be its true early W prefix. Suppose x belongs to
some tight lift A with W trace D contained in I. Remove x and all
its strict P-successors from A, obtaining S. Its W part is still D
since x can legally enter at I. The bit at S equals the early bit.

For nonempty U(x) write I = K+a, where a is its last prerequisite.
Let B = T(K), which must omit x. The tight pair A,B has modular rank,

    r(A) + r(B) = r(A ∩ B) + r(A ∪ B).

The gain from adjoining B is therefore constant between A ∩ B and
A by diminishing returns. Both S and S+x lie in that interval.
Thus x has equal marginals at S and S ∪ B. The latter has W trace
I since a belongs to D, so [locality](SWAP_COMPONENTS.md#exact-final-round)
proves the claim. For empty U(x) use locality alone.

In particular once x belongs to T(J(x)), its early bit is the
same for every remaining W extension. This also holds immediately
after the flip, since adding x when eligible cannot increase the
new slack and all its predecessors are present in the old lift
there. More explicitly, at any retained trace containing U(x) the
old greatest minimiser contains the predecessors. If it already
contains x it remains optimal after the discount. Otherwise adding
x costs one before the discount and zero afterwards.

## Charging a ready loser

A ready x that wins in H is charged to itself. There are at most
m such labels since each was a loser in v, by [dot matching](EXCHANGE_COVER.md).
A ready x that loses in H is charged to a W label which goes from
possibly losing to certainly winning. This argument also works for
the selective batches.

Write J = J(x), D = D(x) before the update. The true early prefix I
contains J. At T(I) all predecessors are present. If x were missing
it would raise rank there by greatestness, contradicting the early
loss by locality. Hence D ⊆ I. The transport lemma applied to T(D)
gives a losing context of trace D.

Choose any Q-maximal w of D outside J. Set U equal to W minus the
weak Q-upset of w, and V = U+w. Then J ⊆ U and D ⊆ V. At T(U), x
is still available and raises rank. Enlarge T(U) by the strict
P-predecessors of w to form S. By the [common pivot argument](SHORE_ANCHORS.md#3-charge-each-possible-new-winner)
using the losing context of trace D, x is available and raises rank
at S but is spanned at S+w. The W trace of S is U.

* **Before the update** there is a legal extension respecting Q in
  which w loses. Take S, then x, then w. The two labels are
  available at S and are parallel after contracting S. The prefix
  is legal also for Q because U and V are Q-ideals. Moving all
  outsiders to their early positions for that W order only adds
  predecessors of w, so w can lose even in an early order.
* **After the update** w precedes x in every legal extension with
  the retained W order. For a flip this is immediate. The maximum
  of D lies in U(x), because U(x) ⊆ D ⊆ I and I ends at the last
  member of U(x). The comparison certifies w before that member.
  More generally, once the early loss of x is fixed, an early W
  prefix avoiding w would be contained in U. That would make x
  win by monotonicity from S. Thus w must precede the release of x.
* **Permanent membership.** Enlarge S by the actual strict prefix
  of w in any remaining extension. This keeps its W part U since
  every strict Q-successor of w follows it. The union still omits
  x and x is available, so x raises rank there by locality. Adding
  w still spans x. Hence w raises rank on the union and therefore
  also on its own prefix.

Consequently different losing flips cannot charge the same w.
This proves the bound. The algorithm need not know during a flip
which type of charge it will receive.

## Selective batches

For each distinct scheduled prerequisite set in a selective batch,
take a first missing label at that set's least eligible trace, at or
below a scheduled label with that set. It is ready, is itself
scheduled and has that same set. The above proof applies with the
existing auxiliary deadlines. Inserting an outside label never
violates them. After the update and its projection the representative
belongs to every eligible greatest lift by its new deadline. Thus
its early bit is fixed by transport. No two losing representatives
in the same batch charge the same w either. They would raise rank
at the identical S and become spanned at S+w, giving a forbidden
outside exchange. The total number of searches across batches is
therefore at most 2m. This counts queries even if an already known
maximum makes one free.

## Why one-at-a-time flips can sort

Take a uniform rank-m matroid with W a basis and a chain of m−2
outsiders, each requiring the same two W labels. Forecast W first.
On inputs with those two cheapest, the flips identify the other
m−2 labels in decreasing order. Initially the first outsider can
enter a minimum lift only with all m cover labels. After j flips
the first j queries have put the j dearest labels in order after
the rest. The next outsider can enter a minimum lift precisely
when the two prerequisites and at least m−j cover labels are
present. Indeed the first j outsiders have unit discounts and the
next has none, so it needs the rank already full. The least such
ideal consists of the m−j remaining labels. This proves the claim
inductively. The single shared deadline of the batch method avoids
this sorting cost. The linear count of queries alone cannot bound
their comparison cost.

## Verification boundary

[Lean](../../LinearMatroid/ShoreFlips.lean) checks the forecast
discount, maximum test, rank arithmetic of transport, possible loss
and permanent winner step. The lattice construction, choice of
charges and full iteration remain written arguments.
The [flip checker](../../scripts/check_shore_flips.py) tests all
ready choices on 4,010 cover orders, reaching 4,166 terminal paths
with 3,188 traversed flips, including 219 losses. The
[batch checker](../../scripts/check_shore_rounds.py) also tests
the permanent charges for selective updates, including 540 losing
representatives. These use finite rank tables for the projection.
