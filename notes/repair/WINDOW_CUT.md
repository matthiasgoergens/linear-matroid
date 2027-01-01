# Exact repair at a different price scale for each label

[Private forecasts](PRIVATE_FORECAST.md) let every label choose a different successful proposal, with logarithmic comparison cost in the list size for bounded pivot depth.

Fix any matroid on n labels, a strict true cheap-first order p and a
forecast order q. For example take any public basis first and the
rest in label order. Only comparisons of true weights cost anything.
Any cost of preparing q is extra. No distribution is assumed.

We give one exact algorithm. Its cost depends on small intervals
of the **unknown** order. It can afford to keep narrowing expensive
intervals because it pays only for labels still in play. To justify
this we first compute exactly how bad an order forecast can become
when an arbitrary subset of decisions has been settled correctly.

## The cut experiment

Write G for the true minimum basis. To freeze a label means to
contract it if in G and delete it otherwise. For any set A let
H(A) be greedy in order q with everything outside A frozen, adjoining
the forced winners. For an interval W of p cut into consecutive
pieces L,R (either may be empty), define

    D(L,R) = (G ∩ L) ∪ (R − G),
    e(L,R) = |G ∩ L| − |H(D(L,R)) ∩ L|.

Thus the experiment leaves just true winners on the left and true
losers on the right free. The error counts right labels taken in
place of left ones. The algorithm does not need the winner labels
in this definition.

**Worst retirement lemma.**

    e(L,R) = max over A ⊆ W of |G ∩ L| − |H(A) ∩ L|.

Starting from A, first free every left winner and delete every left
loser. Every previously chosen right label persists. Forced right
winners stay forced, and for other right labels the context of
predecessors can only shrink. Thus the left count cannot increase
since the total in W is fixed. Now force every right winner and
free every right loser. This can only enlarge the predecessor
context for left labels, so the left count again cannot increase.
We have reached D. This argument works across arbitrary interleavings
in q. It does not say that every individual membership prediction
gets worse.

One consequence is monotonicity when narrowing a window around
the same cut. Every smaller choice of free labels was already
allowed in the larger window. If the cut slides across frozen labels
the deficit for that free set is unchanged.

Another bound uses only the matroid and p. In the slice N on W
(contract all earlier labels and delete all later labels),

    e(L,R) ≤ r_N(L) + r_N(R) − r_N(W).

Indeed all expanded answers restrict to bases of N and G fills
L to rank. To see the restriction statement, freezing everything
outside W gives precisely N on W. The true winners before W span
the earlier labels, and the true winners after W are independent
over everything through W. Further freezes inside W therefore
give the usual minors of N. The connectivity bound is attained
if q reverses p, by taking A = W. With a good forecast the
difference can be large, even zero error at every cut of a
highly connected matroid.

## Local cost and theorem

Bisect the true order recursively into halves (smaller first for
odd length), retaining singletons. At level s, in the cell of x,
take e at each of the two cuts immediately before and after x.
Let w(x) be the first level s ≥ 0 where **both** are at most s.
By monotonicity every later level passes too. The singleton level
always passes.

**Theorem.** There is a Las Vegas exact algorithm using expected

    O(n + Σ_x w(x))

comparisons. For any known general exact rate J ≥ 1 on minors we
can replace each w(x) by min(w(x),J). In particular we may take
[J of order (1+log* n) log(2+log* n)](../general/FUTURE_TREES.md).
Thus it is enough for the average capped cost to be bounded. Neither
the w's nor any true cells are advice. The theorem also holds if
one substitutes the larger connectivity statistic throughout.

For example take m parallel pairs and present one endpoint of each
in the first half of p and the other in the second. Reverse p for
the forecast. The [ordinary prefix repair](PREFIX_REPAIR.md)
initial area is m². Here all w are at most one. Another distinction
is that an arbitrary problem on a contiguous set of h labels in
direct sum with this example costs at most O(n+hJ) if the two
halves of pairs still straddle the root boundary. We need not tell
the algorithm which h labels these are.

## Algorithm

Initially all labels are live. At budgets t = 1,2,4,8,… do the
following, stopping whenever the live set is empty.

1. In the **live order alone**, bisect recursively to depth 2t by
   linear selection. For each resulting cell solve on the slice
   of the live minor obtained by contracting all earlier cells and
   deleting all later ones. The ground set of a cell need not be
   consecutive in the original order.
2. Start each cell with greedy in q restricted to it. Perform t
   [parallel prefix updates](PREFIX_REPAIR.md#parallel-update).
   In an update each row nominates the cheapest of itself and all
   outsiders that can replace it. For each distinct nominee replace
   its dearest nominator. Keep all labels in the cell for these t
   rounds. Every positive true prefix deficit drops by at least one
   per round.
3. At this new basis find every vertex incident to an improving
   fundamental exchange. Two batches of set extrema suffice, testing
   the cheapest alternative per row and dearest per outsider. Freeze
   every nonincident label according to the new basis. The incident
   labels form the next live set. Discard the artificial cell
   boundaries.

The slice answers concatenate to the true greedy answer of the
live minor since their intervals are ordered. An outsider with
no improving edge is last in its fundamental circuit, and a row
with no improving edge is first in its fundamental cocircuit.
Thus all actual freezes are correct. In particular the next live
minor is again obtained by freezing the complement according to G.
At singleton resolution no exchanges remain.

## Charging holes left by earlier decisions

In a live cell A the starting answer expanded with the true
outside decisions is exactly H(A). Indeed in the live minor the
true winners of earlier cells span those cells, and the true later
winners are independent over everything through A. This is the
slice argument above applied after the actual retirements.

If A lies inside one original level-t cell, every x in A with
w(x) ≤ t retires this phase. Its initial deficits at both adjacent
live cuts are at most t by the worst retirement lemma in the original
cell. The two cuts there can be taken immediately next to x in the
original order, regardless of how many labels are missing. The
updates make them tight. An improving exchange entering the basis
at x would witness a deficit just after x. One leaving at x would
witness a deficit just before x. Neither can occur.

How many labels can be in live cells straddling original level-t
boundaries? At most 2^t such cells exist since their live intervals
are disjoint. If 2^(2t) ≥ n they are singletons and none straddle.
Otherwise each has size at most ceil(n/2^(2t)). Hence with L_t
the number live **after** this budget,

    L_t ≤ #{x : w(x) > t} + 2n / 2^t.

The test uses the original partition only for this count. Trying
to maintain exact medians of the original labels when narrowing
the live cells would lose the saving.

Each phase costs expected O(t) per label live at entry, by
[batched set extrema](../../THEORY.md#verification-and-sampling).
The next budget is 2t. Summing the first term of the bound with
factor 2t charges O(w(x)) to each label by geometric growth. The
second term costs O(n) in total. To cap the bound, stop before the
first budget exceeding J and solve the live minor exactly at rate
J. Its price per live label is at most that next budget. This
establishes the capped sum.

## Limit and checks

The local errors can stay large at many levels. For example in a
direct sum of contiguous uniform blocks of size about √n with
reversed forecast, most coarse cells contain many whole blocks.
The relevant error can be large **inside** a block even though
the direct sum itself is easy. The algorithm can always be run
separately on known summands. The bound does not yet provide an
order forecast with bounded average cost in general.

[WindowCut.lean](../../LinearMatroid/WindowCut.lean) proves the
two changes of predecessor context and the extremal inequality
given equality of expanded basis sizes. It also checks the
straddling arithmetic. The phase analysis is a written proof.
[Small checks](../../scripts/check_window_cut.py) compare 116,352
free sets and cuts with the extremal forecast and run 247 instances
through the live algorithm. They use explicit scans in place of
fast extrema and check charges and answers, not comparison cost.
