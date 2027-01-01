# Linear comparisons through sparse submodular tables

[Short inversion pairs](FRAME_ROUTES.md) extend the routing method to large frame and dual frame tables, with linear comparisons under a growth condition.

[Unions with large, overlapping operands](UNION_ROUTES.md) admit
expected linear comparisons for arbitrary mixtures of paving, dual
paving and bounded-size matroids with linear total incidence. The
same holds for rank errors O(s/log₂²(2+s)) from uniform on s labels.

Consider any matroid rank given by

    r(X) = min_Z F(X ∪ Z),       F(U) = Σ_i f_i(U ∩ S_i).

X ranges over subsets of n visible labels, Z over subsets of hidden
variables. The local functions are finite submodular tables. Define

    w_i = max_{A ⊆ S_i} [f_i(A) + f_i(S_i−A) − f_i(∅) − f_i(S_i)],
    B   = n + Σ_i |S_i| ⌈w_i⌉.

**Theorem.** On every fixed order the exact minimum basis takes

    O(n log₂³(2+B/n))

expected weight comparisons. This includes every minor and dual with
the original size parameters. Use public tie breaks, positive n and
free unweighted computation. The algorithm uses finite games and
exhaustive enumeration. This is a comparison bound only.

In particular O(n) bounded-arity, bounded-width tables give **linear
comparisons**, even at unbounded variable degree and with arbitrary
cycles. This includes unions of arbitrary bounded-size matroids with
O(n) total incidences. Use one hidden copy per label, the operand ranks
on hidden copies, and a width-one penalty [x present, copy absent]
per label, as in [the union construction](LOCAL_TRANSPORT.md#4-an-application-beyond-job-assignments).
A rank table has width at most its rank. No base orderability is needed.

We combine [local transport](LOCAL_TRANSPORT.md) with
[adaptive prediction](ADAPTIVE_BALLS.md). The paired endpoints need
not be legal exchanges at both bases. Also, a path entering a
high-degree variable has too many ways to continue. Here are both fixes.

## 1. Which graphs the predictor actually needs

Consider m live labels and a public graph D of degree at most 2^t,
t ≥ 1. For each strict order P let G(P) be the answer. Allow a hidden
bipartite graph J(P) ⊆ D directed from winners to losers, all edges
strictly forward in P. Suppose that

* given G(P), at most 2^b different graphs are possible, and
* for every P,Q there is a matching from G(P)−G(Q) into G(Q)−G(P)
  missing at most δm sources, using edges of J(P) whose reversals
  belong to J(Q). Here δ = 1/100000.

Then one can predict a rank-sized set with fewer than m/96 expected
misses using expected O(m log₂³(2+t) + b) comparisons on every input.
A fractional matching suffices by bipartite matching integrality.

To check this variant of the [prediction lemma](ADAPTIVE_BALLS.md#the-interface),
run the hidden decomposition there on J(P) in place of the fundamental
graph intersected with D. The proof that every sealed block ends at
its trigger uses only that all edges point forward and the block is
connected. After the boundary deletion every crossing goes from an
earlier winner block to a later outsider block. Add b bits to the
record before decoding the forest degrees. Now the decoder knows
exactly the bipartite graph needed for that step. The sorted anchor
lists still use D. The [row lemma](../prices/CHAIN_PROBE.md#the-row-lemma) needs
O(1+b/m) comparisons per row, since the logarithm of the number of
records increased by b. This preserves both exception bounds.
The overlap learner uses only cell sizes, and every matched pair
reverses, so it is unresolved on the shared transcript. It must lie
in the same cell on both sides unless exceptional. All remaining
probability, potential and minimax estimates are unchanged.

## 2. A small description of all local time comparisons

Fix a minor with m > 0 live labels. Fix contracted visible bits to
one and deleted bits to zero and subtract the rank of the contracted
set as a constant. This represents the minor by the rank formula.
Fix hidden bits present in the greatest minimiser at the empty input
or absent in the greatest minimiser at the full input. The greatest
minimisers are nested by submodularity. These fixings cannot increase
the widths by the [restriction argument](LOCAL_TRANSPORT.md#1-give-every-variable-a-time-in-each-order).
We can thus use the original budgets. Modular tables (width zero)
can be replaced by constants and unary terms, which have no traversals.
Indeed equality between the marginal at the empty set and at the
complement of each singleton forces a constant marginal.

For order P give the visible labels times 1 through m. For each visible
prefix choose the greatest minimising hidden set. Write p(v) for a
variable's first time of appearance in the joint chain. Only the
analyst knows the chain. Given the visible optimum G, we **do** know
the nonnegative submodular function

    s(U) = F(U) − |U ∩ G|.

Here F denotes the normalised restricted sum. The joint chain consists
of tight sets (s = 0), because G has exactly prefix rank in each
prefix. Conversely a tight set with a given prefix as visible trace
is minimising for that prefix. The full set is tight.

Define R(v) as the visible part of the intersection of **all** tight
sets containing v. Tight sets are closed under intersection and union
by nonnegativity and submodularity. Hence

    p(v) = max { P(x) : x ∈ R(v) },                 max ∅ = 0.

Indeed membership implies that all prerequisites are present. Once
they are present, unite the current chain set with the defining
intersection. The result is tight with unchanged visible trace, so
greatestness puts v in the chain already.

For any public list of L pairs (u,v), ask for the latest member of
R(u) ∪ R(v), omitting empty unions where both times are zero.
Membership of this answer in R(v) is equivalent to p(u) ≤ p(v).
Membership in both sets detects a tie. **Just the histogram** of
the latest members suffices. Any competing assignment with the same
counts and each answer in its prescribed union has the same sum of
true positions. Changing any answer strictly decreases this sum.
The decoder therefore recovers the assignment by enumeration.
The number of histograms is at most binomial(L+m,m), costing
O(m log₂(2+L/m)) bits. No comparison with a hidden time is made.

## 3. Restricting how a path can continue

Put T = ⌈4B/(δm)⌉. Ignore tables with more than T variables in the
public graph. Their total width is at most B/T. The number of ordered
local pairs in the other positive-width tables is at most TB.

For P,Q use the shortened local flows from
[local transport, §2](LOCAL_TRANSPORT.md#2-local-transport) **before**
joining them. A table sends at most w_i in total, and each traversal
u → v satisfies p(u) ≤ p(v), q(u) ≥ q(v). At each variable total
outgoing minus incoming mass equals the difference of the two visible
greedy bits, or zero at hidden variables. These properties allow us
to re-pair flow at a variable arbitrarily.

Give table i exactly ⌈w_i⌉ lanes, each touching all its variables.
Pack the traversals into lanes of capacity one, splitting fractionally
as needed. Each traversal stays in one lane from start to finish.
A port at a variable is an incident lane, or a single terminal port
at a visible variable. There are at most B ports overall. Each port
has at most one unit arriving and one departing. At a source add one
unit arriving on the terminal port, at a sink one departing there.
Total arrivals and departures now agree at every variable.

For each variable of d > 0 ports fix publicly a bipartite graph
between arriving and departing ports, of maximum degree O(T²) on
both sides, meeting every rectangle with both sides of size ≥ d/T.
For existence take the union of 3T² independent uniform perfect
matchings. A fixed rectangle is missed with probability at most
exp(−3T²(d/T)²/d) by sampling without replacement. There are at
most 4^d rectangles. Exhaustive search works.

Join arriving to departing mass greedily along allowed edges until
no positive pair remains. The unmatched amounts on the two sides
are equal. They are less than d/T each, since otherwise their
supports would give a missed rectangle. Across all variables less
than B/T arriving mass is stranded. This uses only fractional flow,
so there is no rounding charge per variable.

Decompose the joined flow into paths and cycles, treating unmatched
ends as terminals. Of the paths starting at actual sources, at most
B/T mass ends at a defect. Discard paths touching an oversized table
at cost at most B/T by its flow budget. Discard paths with more than
T traversals at cost at most B/T since total traversals have mass
at most B (empty tables send nothing). Thus fewer than δm sources
are lost. Surviving paths end at actual sinks, with at most unit
load there. They are weakly increasing in p and decreasing in q,
hence strictly inverted at their distinct visible endpoints.

## 4. The public graph and the hidden graphs

Start from a terminal port, use a permitted port transition, traverse
a table in the same lane, and repeat until exiting via a terminal
port. Permit the reverse of the entire convention as well. Use at
most T traversals and only tables of size at most T. Let D join all
distinct reachable visible endpoints. At most 3T² choices occur per
transition, at most T per traversal, and the initial convention has
two choices. Therefore log₂(max degree + 2) is O(T log₂(2+T)).
This counts potential walks without knowing either order.

Let J(P) retain winner-to-loser pairs admitting such a walk weakly
increasing in p. A surviving flow path belongs to J(P) and its
reverse belongs to J(Q). The first convention uses the bipartite
port graphs forward throughout, the reverse convention backward
throughout. The histogram in §2 for L ≤ TB ordered pairs determines
J(P) given G(P). Its bit cost is O(m log₂(2+B/m)). For a dual call
reverse the visible order, complement the answer and transpose the
hidden graph. All bounds persist.

Section 1 now gives the required prediction for each minor at cost
O(m log₂³(2+B/m)). Apply [fresh prediction repair](../repair/PREDICT.md).
As in [adaptive prediction, §3](ADAPTIVE_BALLS.md#3-prediction-and-exact-repair),
the at most three recursive calls have conditional expected total size
at most 31m/32. Charge a call by a constant times
log₂³(2+B/n) n^α m^(1−α) for α = 1/100. Concavity gives contraction
factor 3^α (31/32)^(1−α) < 1, proving the theorem.

## 5. Large tables with small marginal changes

Here is another sufficient condition, particularly for matroid union.
Suppose each local marginal varies by at most one across contexts.
Fix any η > 0. Replace the earlier budget by

    C = n + Σ_i |S_i| + Σ_i w_i log₂^(1+η)(2+|S_i|).

Then **C = O(n) suffices for expected linear comparisons**. For example,
one may union uniform matroids on disjoint or overlapping s-element
supports of rank at most s/log₂²(2+s), with linear total incidence.
The same conclusion holds for arbitrary operands under the same
rank bound, or with corank in its place. A single unrestricted
n-element operand can still violate the hypothesis.

In the shortened local flow each variable only sends or only receives,
in amount equal to the absolute difference of two averaged local greedy
marginals. Thus one port per incidence suffices regardless of width.
Use T = ⌈4C/(δm)⌉, α = 1/(1+η), and omit tables of arity greater than
A = ⌈2^(T^α)⌉ from D. Their total width is at most C/T. The remaining
local time pairs number at most AC. The same defect and length estimates
apply since total ports and total traversal mass are at most C.
Now t = O(T log₂(2+TA)) is polynomial in T. The histogram costs
O(m log₂(2+AC/m)) = O_η(m T^α) bits. This absorbs the overlap cost
O(m log₂³(2+t)). All these arguments allow an arbitrarily small
**constant** δ in §1. With that change the prior loss bound there
is 14δ, hence expected Hamming error is at most 28δm by the same
minimax argument.

To sum the costs for any α < 1 use [four-corner repair](../repair/SQUARE_REPAIR.md#four-corners).
Choose a constant sample rate p > 0 so small that
4^α (4p)^(1−α) < 1 and then take 28δ ≤ p². Recompute the prediction
on every call. The four children have conditional expected total size
at most 2pm + 2p²m/p = 4pm. By concavity, their expected sum of
sizes to power 1−α contracts by the displayed factor. This pays
O_η(C^α n^(1−α)) comparisons including filters. If desired truncate
after depth d by sorting the remaining leaves. Their expected sorting
cost is at most O(n log₂(2+n) (4p)^d), so finite d suffices.

## What is verified

[Lean](../../LinearMatroid/RouteTimes.lean) proves the tight-set argument
and recovery of local comparisons from equal histograms under the
stated clock axioms. [Port accounting](../../LinearMatroid/RoutePorts.lean)
checks the local defect bound from rectangle hitting, aggregation and
surviving mass from the three loss budgets. [Local transport](../../LinearMatroid/LocalTransport.lean)
and [adaptive prediction](../../LinearMatroid/AdaptiveBalls.lean) have
separate partial formalisations. The flow construction, prediction
reduction and overall complexity proof here are mathematical proofs.
The general linear question is open. A single table containing the
whole matroid can have B quadratic.
