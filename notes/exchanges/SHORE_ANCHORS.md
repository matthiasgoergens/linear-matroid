# Shared deadlines for a projected solve

[Adaptive deadlines](SHORE_ROUNDS.md) target at most 2m labels per pass.
A long run requires a chain of simultaneous winners with strictly
increasing prerequisite sets.

Suppose W meets every [possible exchange](SWAP_COMPONENTS.md) under
the current strict comparison order P. Let C be its complement,
m = |W| > 0 and L(m) = (1+log* m) log₂(2+2 log* m). We minimise
with public tie breaking. Only comparisons count.

**Theorem.** Choose a public linear extension and let v be its greedy
basis vector. In each of two directions form the following family of
intervals of subsets of W.

1. Keep W and the predicted losers in C, taking the induced order
   (including all transitive relations). Write U(x) for the W labels
   strictly below x.
2. For every Hasse edge y < x between retained outside labels include
   the interval of sets R satisfying U(y) ⊆ R ⊆ U(x).
3. For the other direction reverse P, dualise and complement v.

Choose sets hitting every interval in each direction. Let k be the
total number of distinct sets needing a maximum search across the
two directions, counting directions separately. Empty sets and sets
with a known greatest member cost nothing. Exact optimisation takes
expected

    O(m L(m) + m log₂(2+k/m))

additional comparisons on each input. In particular the first term
alone suffices when k = O(m), regardless of height or the number of
outside labels. After comparing only W, at most **4m** outside labels
remain undecided.

This interpolates between [one projection](PROJECTED_SHORE.md) and
[two extreme orders](FREE_SHORE.md). Choosing all lower endpoints
always works. A vertex cover of the indicated Hasse edges also works
by choosing the prerequisite sets of the selected endpoints. Interior
sets can serve several edges even when no endpoint is shared. In
particular a family of intervals has a common point exactly when
the union of its lower endpoints lies inside the intersection of
its upper endpoints. The choice of systems can use unlimited
unweighted search.

For example take a rank-m uniform matroid, m free core labels, a
chain of t gates with no core prerequisites, and one extra after
all gates and each possible prescribed (m−t−1)-subset of the core.
Use 1 ≤ t < m. Distinct extras cannot exchange since their combined
prerequisites span. With the core first in the reference, all gates
and extras are predicted losers. Every required interval contains
the empty set. This takes **zero** deadline comparisons even for
t near m/2 and exponentially many extras. In the [layer approach](SHORE_MAXIMA.md)
the height charge can be quadratic here. This example illustrates
the reduction, with no claim of hardness for uniform matroids.

## 1. Impose deadlines only on the auxiliary problem

Work in the forward direction. Use a [batch of set maxima](../../THEORY.md#verification-and-sampling)
on W to find the last member t of each nonempty selected R. Retain
the resulting comparisons on W. For every edge y < x choose one
hitting set R. Require a full P-ideal A to contain y whenever it
contains t. For empty R require y unconditionally. These are
**artificial constraints on lifts**. They make no assertion about
the true order of y and t.

For each ideal I on the strengthened W order, at least one lift
exists with A ∩ W = I. Include the downclosure under P of I and
all labels whose deadlines have fired, taking their predecessors
too. This adds no new W labels because every fired deadline includes
U(y) in I. The allowed lifts are closed under union and intersection
across all I. This also explains why a set strictly inside the
interval works. Its maximum comes late enough to allow y to enter,
yet by the time U(x) is present it has certainly fired.

## 2. One answer on the cover

On allowed lifts put s(A) = r(A) − v(A). Minimise this slack at
each trace I to get h(I). It is integer submodular by uncrossing.
Use the true W order to obtain its greedy increments g. The initial
constant h(∅) can be positive because some deadlines are unconditional.

As in the [projection price argument](PROJECTED_SHORE.md#2-solve-one-projected-problem),
the greatest minimisers along the actual prefixes are nested. Refine
them to a P-extension. Each g coordinate sums greedy bits minus v
over a disjoint segment, possibly omitting an initial or final
segment. Any two legal greedy bases differ in at most m exchanges
by [dot matching](EXCHANGE_COVER.md), so ‖g‖₁ ≤ 2m. Normalise h at
the empty set and use [count repair](../repair/ROOT_REPAIR.md)
with the modular shift as forecast. This costs expected O(m L(m)).

Call an allowed lift tight when

    s(A) = h(∅) + g(A ∩ W).

The right side is a lower bound by the greedy inequality. Tight
lifts are closed under intersection and union and include the full
set. Their traces are precisely the ideals of a strengthened order
Q on W. Indeed they contain all actual W prefixes, and each trace
is the union of the least traces containing its members. Write T(I)
for the greatest tight lift of a Q-ideal. For each outside label x
let D(x) be the trace of the least tight lift containing x. Then

    x belongs to T(I) exactly when D(x) ⊆ I.

This follows by taking a union with that least lift.

**A single auxiliary basis B saturates every tight lift.** Refine
a maximal chain of tight lifts to a legal order and run greedy.
Every tight lift consists of the common bottom plus whole successive
differences of the chain. Otherwise intersecting it with a chain
member and adjoining the previous member would split a step. On
these lifts the rank equals the modular function v+g extended by
zero off W for g, plus the constant h(∅). The chain determines the
basis count on the bottom and on each difference. Hence |B ∩ A|
equals r(A) on every tight lift A.

In particular on any tight A we can run the same public greedy
order restricted to A and get exactly B ∩ A. Removing earlier
labels preserves its winners and saturation leaves room for no
others. Putting A first is legal since A is an ideal. This gives
a losing context inside A for every x in A outside B.

## 3. Charge each possible new winner

Consider any predicted loser x in C that wins on some legal input
consistent with the comparisons and g. There are at most m of these
in B by dot matching. Suppose x is outside B. Let I be the W prefix
before x on that input. Then x is absent from T(I). Otherwise the
losing context inside T(I) has W part contained in I, contradicting
[monotonicity](PROJECTED_SHORE.md#1-what-a-fixed-w-prefix-tells-us).

Take a Q-maximal member w of D(x) outside I. Put U equal to W minus
the weak Q-upset of w, and V = U ∪ {w}. Then I ⊆ U, x is absent
from S = T(U), and x belongs to T(V).

**Why x is available at S.** All its W predecessors are present.
Every preceding outside forecast loser is present too. Follow a
saturated chain to x in the induced order of step 1. Either the
chain passes a W label or its last edge has a deadline that fired
by U(x). Downclosure gives the assertion. Any first missing
predecessor would therefore be an available forecast winner.
Inserting it cannot violate a deadline since it is outside W, and
cannot increase slack because its forecast is one. This contradicts
greatestness. Likewise inserting x itself must strictly increase
rank since its forecast is zero.

**The common pivot.** Put S' = S ∪ {z : z <_P w}. There is a losing
context J for x inside T(V). Its W part lies in V and must include
w, since otherwise x would lose at S by monotonicity. So J contains
all strict predecessors of w and excludes x. Enlarging S to S'
keeps x available and adds no W label. Hence x still raises rank.
At S'+w it loses by monotonicity from J. Both S' and S'+w are legal.

Two different x charging this w would be available parallel nonloops
after contracting the **same** S'. This contradicts the cover.
There are thus at most m further possible new winners. The argument
allows different witnessing inputs for different x.

## 4. Finish

Repeat in the reverse direction for predicted winners that might lose.
The dual exchanges are the same by complementing adjacent swaps.
Enumerate the possibilities, fix the certified outside bits and
solve the remaining minor on at most 5m labels by the
[ordinary algorithm](../general/FUTURE_TREES.md). The two batches of
maxima and the three solves give the claimed bound. No general
linear bound on the cost of finding useful deadlines is assumed.

## A sorting obstruction even with a freely chosen forecast

Fix the cover and the original comparison order in the theorem.
Requiring the maxima for all its indicated intervals can cost
Ω(m log m) comparisons, even if we choose v after seeing the input.
This lower bound concerns that requirement alone.

Use a uniform rank-m matroid with m = 2p, p ≥ 4. The cover consists
of p data labels aᵢ and p helpers bᵢ, indexed modulo p. Put a chain
of m−5 gates outside the cover. For each unordered pair i,j of
distinct indices form

    Sᵢⱼ = {aᵢ, aⱼ, bᵢ₊ⱼ}.

Add two outside labels yᵢⱼ < xᵢⱼ after all gates and all of Sᵢⱼ.
There are no other requirements. Two distinct triples meet in at
most one label, since one shared data label and the sum determine
the pair. Thus the joint prerequisites of any two labels from
different pairs already have rank at least (m−5)+5 = m. Within
a pair and along the gates the labels are ordered. This verifies
the exchange cover. Either label of each pair can win by taking
its prerequisites first, or lose by putting the cover first.

At most m pairs contain a forecast winner. In every untouched pair
the edge yᵢⱼ < xᵢⱼ survives in the forward induced Hasse diagram
and its interval is the singleton {Sᵢⱼ}. Take inputs with helpers
first, then the data in arbitrary order, then all outside labels in
a fixed legal order. Each requested maximum gives the exact relative
order of its data pair. At a leaf giving the forecast and requested
answers, only m pair orientations can be unspecified. Hence at most
2^m of the p! inputs can reach that leaf. The comparison bound is
at least log₂(p!) − m on average under the uniform distribution,
by the binary tree entropy bound, also for always-correct randomised
algorithms by fixing their coins.

All these inputs have the same optimal basis W. Even certifying it
only requires comparing the last cover label to the first gate
after finding that maximum. The argument leaves room to add useful
comparisons first, discard certified bits, change the cover or avoid
identifying the maxima altogether. In particular it gives no
superlinear lower bound in the full ground-set size.

## Verification boundary

[Lean](../../LinearMatroid/ShoreAnchors.lean) checks propagation of
a loss, availability given the earlier loser and winner conditions,
and the common pivot from two lift contexts. The lattice, saturation,
deadline construction and cost analysis are written proofs.
The [checker](../../scripts/check_shore_anchors.py) exercises all
extensions in 541 seeded and explicit deadline systems, covering
55,374 order/system combinations and 543 pivot assignments. It
checks saturation, the budgets, the common contexts and injectivity.
It uses rank enumeration in place of the comparison solvers.
