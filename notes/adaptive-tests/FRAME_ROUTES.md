# Short inversion pairs for unions of graphic and frame matroids

[Disjoint cycles across blocks](CYCLE_PACKING.md) give a separate linear case including high-girth graphs without growth restrictions.

Take matroid union on n labels with O(n) total operand sizes. Allow
graphic and cographic operands, or more generally frame matroids
(representations with at most two nonzeros per column) and their
duals, even over different fields. Also allow arbitrary bounded-size
operands. Write H = 1 + log* n. On every strict order an exact
minimum basis takes expected

    O(n √log₂(2H) · 2^[4√log₂(2H)])

weight comparisons. This is o(n H^ε) for every fixed ε > 0. The
bound includes minors and duals at original size. All unweighted
computation is free.

**Linear case.** Make a graph on the rows of each frame presentation,
joining the two supports of a column. Suppose row degrees counting
incidences are bounded and every radius-r ball in each such graph
has at most 2^O(r^α) vertices for some fixed 0 < α < 1 and r ≥ 1.
Then expected **O(n)** comparisons suffice. There is no growth
requirement on the combined network. For example the same labels
can form edges of two unrelated square grids. We can select a
maximum number at minimum cost so they admit a colouring with a
forest of the first grid in red and a forest of the second in blue.
A label can occur in many operands.

The result also permits the hidden submodular projections below.
The main step is local. We can choose a few coordinates to erase
**after seeing one of two optima**. In the projection, every exchange
at that optimum joins nearby columns. Erasing coordinates can spoil
only as many inversion pairs as the number of coordinates erased.

## 1. One frame table

Let s count columns and discard empty rows. For unrestricted growth
we can assume bounded row incidence with O(s) size. Split a row of
degree d into d private copies along a path, putting each incident
entry on its own copy. Add the d−1 consecutive coordinate differences
as extra columns to contract. Modulo these differences the copies
represent the same coordinate. The extra columns form a forest and
are independent. The growth condition for the linear case may also
be imposed directly on any supplied bounded-degree expansion of
linear size.

For integer T ≥ 2 form a public undirected graph on columns. Link
two if some supporting rows are within distance 4T in the row graph.
Maximum degree plus two is at most 2^O(T), or 2^O(T^α) in the
linear case. For two strict orders P,Q with greedy bases G,H' we claim
there is a matching between G−H' and H'−G missing O(s/T) per side,
using public links x,y with x earlier in P and y earlier in Q.

Form the row graph of the two-entry columns of G alone. It is a
pseudoforest, including possible parallel edges. Each connected
component has at most as many edges as vertices by independence.
Root a spanning tree per component. Among the T residue classes of
tree depth modulo T choose a smallest one, over the whole forest.
Project the matrix by dropping that class of rows. This drops at most
O(s/T) dimensions. Each surviving tree piece has diameter at most
2(T−1), since no surviving ancestor path spans T levels. The one
extra edge in an original component can join at most two pieces.
Thus all surviving components have diameter at most 4T in the
original row graph.

Write A,B for the two projected answers. Projection preserves all
spanning relations, so A ⊆ G, B ⊆ H'. Also |G−A| ≤ O(s/T). Every
exchange of x in A for y outside A uses a public link. Indeed the
projected A columns live in separate coordinate components of the
surviving graph. A nonzero coefficient of x in the unique expansion
of y requires a surviving coordinate of y in that component. This
works for singleton supports too. A zero column cannot exchange.

Use the [one-sided feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
in the projection at A. Retain just pairs between the original
differences. For x in G−H' missing from A charge x itself. For such
x still in A whose partner is in G charge its partner, which lies in
G−A and in H'. All charges are distinct. This proves the claim with
**one** rank loss. Feasibility at the second basis is unnecessary.

The same claim holds on all minors at original size by putting
contracted columns first and deleted columns last in fixed orders.
The two full greedy answers agree outside the live set. This handles
the path expansion as well. Dualising reverses orders and exchanges
the two sides. The public graph may simply be restricted.

## 2. Composing the tables

More generally suppose the matroid rank is a minimum over hidden
Boolean variables of a sum of submodular tables as in
[local transport](LOCAL_TRANSPORT.md). Allow the local ranks above
and bounded-arity submodular tables whose marginal at each variable
varies by at most one. Modular terms are free. Let C be n plus the
sum of arities, including the linear-size frame expansions in this
account. Assume C = O(n). For matroid union use one hidden bit per
label and the operand ranks on the hidden copies, plus the penalty
[visible present, copy absent] per label. This is the usual union
rank formula. A uniform term can also be implemented by a hidden
bit z with cost r[z] plus one such penalty per input.

On a minor with m live labels take 0 < δ ≤ 1/100000 and put
T = ceil(K C/(δm)) for a sufficiently large absolute K (depending
on fixed size bounds). Use the entry times p,q and the two mixtures
of joint greedy refinements from [local transport, §1](LOCAL_TRANSPORT.md#1-give-every-variable-a-time-in-each-order).
Fixing input or hidden bits just takes minors of the rank tables
up to constants. For each pair of refinements do the following.

* On frame and dual frame terms use §1 on their restricted orders.
  Complete each matching arbitrarily, marking added arcs bad.
  Average over the two mixtures. Bad mass totals O(C/T). Every
  good arc is weakly forward in p and backward in q.
* On bounded terms use the shortened flow of
  [local transport, §2](LOCAL_TRANSPORT.md#2-local-transport), allowing
  all local pairs. This part has no bad arcs.

Before joining tables the divergence at each variable sums to
the difference of visible greedy bits or zero at a hidden variable.
Each incidence has at most one incoming and one outgoing unit,
including bad arcs. For averaged frame matchings this follows before
averaging, separately for each direction. No shortcutting across
good frame links is needed or assumed.

Use the [sparse port transitions](ROUTE_TIMES.md#3-restricting-how-a-path-can-continue)
with one port per incidence and one terminal per live label.
Their public bipartite graphs have degree O(T²) and leave O(C/T)
mass stranded. Follow flow from sources. Discard paths that strand,
use a bad arc or exceed T table traversals. Total traversal mass
is O(C), and therefore at most δm sources are lost in mass. The
remaining paths pair opposite differences and give strict visible
inversions. Fractional matching suffices by integrality.

Put a public edge between all possible endpoints of such walks
in either transition convention, ignoring times and omitting bad
arcs (allow all public local links). Its log maximum degree, adding
two, is t = O(T²), by multiplying choices along a walk. On each
order retain winner-to-loser edges admitting a walk weakly increasing
in its entry times. The paired endpoints are retained in both worlds
in opposite directions. By the [time histogram](ROUTE_TIMES.md#2-a-small-description-of-all-local-time-comparisons),
given a visible optimum the extra bits b to describe this hidden
graph are at most

    O(m log₂(2 + C·2^O(T)/m)) = O(m T).

Indeed request just the local time comparisons for all public links,
plus the bounded tables. In the linear case b = O(m T^α).
This cost concerns individual table links, even though a whole
visible walk can have many more possible destinations.

## 3. Price when accuracy varies

The [hidden-graph prediction lemma](ROUTE_TIMES.md#1-which-graphs-the-predictor-actually-needs)
gives an expected Hamming error at most 28δm, with comparison cost

    O((b + m log₂³(2+t+1/δ))/δ).                             (1)

Here are the uniform constants implicit in using that argument with
variable δ. In [adaptive balls](ADAPTIVE_BALLS.md) use cell cap
a = ceil(4 δ^(-2)(t+2)^4), radius R = O((t+log a)/δ) and anchor
rate 1/(δa). The anchor comparison bill is O(m R(t+1)/(δa)).
The row lemma costs O((m+b)/δ) to leave δm unresolved. The overlap
learner makes O((log a)/δ) rounds at O(m log² a) each by the power
graph degree bound there. These fit (1). The prior misses bound
13δm and the minimax loss including δ times normalised cost give
14δm misses per order, hence 28δm bits, with constant-factor expected
cost. No δ-dependent constant is left outside (1).

For subexponential power growth take fixed sufficiently small p,
δ = p²/28. The bill is O(m (C/m)^α), with constants depending on p.
[Square repair](../repair/SQUARE_REPAIR.md) uses four or fewer
children of combined expected size at most 4pm. Choose p with
4^α (4p)^(1−α) < 1. Concavity and summation give linear expected
comparisons. One can truncate after finite depth by sorting once
(4p)^depth log₂(2+n) ≤ 1.

For unrestricted growth (1) is O(C/δ²), even on very small minors.
Let L ≥ 2 be a terminal exact rate, for example a constant times
H log₂(2H) from [future trees](../general/FUTURE_TREES.md). Set
D = ceil(2√log₂ L). At depths 0 ≤ d < D use

    j = ceil((D−d)/2),     p = 2^(−j−2),     δ = p²/28.

Cap δ at 1/100000 when necessary. This only changes absolute
constants. A call costs O(C p^(−4)) including filters. At depth d
there are at most 4^d calls, so each level costs O(C·2^(2D)) since
2d + 4j ≤ 2D+2. Expected live volume contracts by 4p = 2^(−j).
The sum of j is at least D²/4, paying for the terminal solve.
This proves O(C D·2^(2D)), giving the stated bound since
√log₂ L ≤ √log₂(2H) + O(1).

## Scope and checks

[Lean](../../LinearMatroid/FrameRoutes.lean) checks the injective
charge when lifting an inversion matching, the depth-residue gap
and the finite cost schedule. The projection, routing, probabilistic
and comparison arguments are written proofs. The [ternary test](../../scripts/check_frame_routes.py)
checked 1,000 random frame instances, including singleton supports,
retaining 5,048 pairs. It tests the local lemma only. No RAM bound
or general linear result for unrestricted frame unions is claimed.
