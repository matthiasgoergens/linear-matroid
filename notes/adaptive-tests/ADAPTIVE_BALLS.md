# Learning where two possible answers can disagree

[Disjoint switches](../lower-bounds/DISJOINT_SWITCHES.md) obstruct a fixed sparse candidate graph even for private-fallback assignments.

[Dense eligibility plus sparse exceptions](DENSE_ASSIGNMENT.md) allows
a bounded-induced-matching graph on top of a sparse assignment system.

[Unions with large, overlapping operands](UNION_ROUTES.md) admit
expected linear comparisons for arbitrary mixtures of paving, dual
paving and bounded-size matroids with linear total incidence. The
same holds for rank errors O(s/log₂²(2+s)) from uniform on s labels.

[Linear comparisons through sparse submodular tables](ROUTE_TIMES.md)
gives exact expected linear comparisons for O(n) bounded-arity,
bounded-width tables with unrestricted variable degrees. This includes
unions of arbitrary bounded-size matroids with O(n) total incidences.

[One matching inside two exchange partitions](../exchanges/DOT_CELLS.md) works
for **every matroid**. Each disagreement pair is connected by reversed
exchanges at both bases. The paths can differ. Lean proves this from
the rank axioms.

**Theorem.** On a bipartite graph with n slots, O(n) incidences and
arbitrary jobs, find a maximum matching minimising the cost of the slots it uses
in expected O(n) weight comparisons on every input. The same bound holds
for all minors and duals with the original size parameter. In particular
it holds for selecting starts of vertex-disjoint paths to fixed exits in
a directed network with O(n) vertices and arcs.

This removes the growth restriction in [the radius method](ROUTE_TOLL.md)
for these classes. It does **not** give linear machine time. We can enumerate
orders, evaluate conditional probabilities and solve finite games for free.
Break ties consistently. All logarithms below have base two.

The key change is to use **two possible worlds**. We hide the remaining
uncertainty of each world in small pieces. We don't know which pieces are
real. But to matter, an exchange must occur inside a piece in *both*
worlds. We learn the neighbourhoods of likely pairs, repeatedly updating
their probabilities. A surprise then has to grow a ball inside a real
piece. This puts a limit on how often surprises can occur.

## The interface

Let D be a known undirected graph on m live labels, maximum degree at most
2^t, t ≥ 1. For an order P let G(P) be the greedy minimum basis. Its
exchange graph has edges b → x from winners to outsiders if replacing b
by x gives a basis. Necessarily b precedes x.

Suppose for every P,Q there is a matching from G(P) − G(Q) into
G(Q) − G(P) missing at most δm on the first side. Matched pairs must be
edges of D and feasible exchanges **at both bases**. In particular they
reverse their order. Take δ = 1/100000 throughout.

**Prediction lemma.** Under this hypothesis, expected O(m log³(2+t))
comparisons suffice to predict a rank-sized set with expected fewer
than m/96 missed winners for every order (m positive).

We prove this in three steps. The first two steps also make sense without
the matching hypothesis.

## 1. Hide the unresolved edges in small pieces

Write a = ⌈δ⁻²(t+2)⁴⌉. Choose the least positive R with

    (1+δ)^R > (1+2^t) a³.

Thus R = O(t+log a), with constants depending on δ. We will use expected
O(m) comparisons. For each true order P there will be a hidden partition
K(P) into cells of size at most a and exceptions Z(P), E|Z(P)| ≤ 5δm.
Every exchange edge in D at G(P) whose direction is still unknown has
an exceptional endpoint or lies inside one cell. The partition and
exceptions may also depend on the preparation coins and transcript.

### A decomposition known only to the analyst

Use the true exchange graph intersected with D, ignoring directions for
distances. Start with all winners isolated. Insert outsiders in increasing
order, adding their edges to all still active winners. Keep all active
radius R balls of size less than a.

If inserting y breaks this invariant, a violating ball contains y and
lies inside the radius 2R ball about y. The radius 3R ball about y has
size at most 1+2^t a³. Indeed a simple path leaves y once and continues
in the old graph, where three successive radius R expansions multiply
size by at most a³. So at some radius j from 2R through 3R−1 the next
layer has size at most δ times the current ball, by multiplying growth
ratios. Seal the ball as a block, and discard the next layer as boundary.
The remaining graph is a subgraph of the old graph, restoring the
invariant. At the end take the remaining components as terminal blocks.

Each sealed block has size at least a, diameter at most 6R and maximum
element its trigger y. Every winner in it has an incident edge inside
the connected ball, hence precedes some inserted outsider. After removing
the boundary, all edges between blocks go from a winner in an earlier
sealed block to a later outsider **inserted after that seal**. Indeed
an already present neighbour outside the ball would be in its boundary.
Terminal blocks have no edges to one another.

Delete the triggers within the blocks. Now all radius R balls inside
each block have size less than a, by the pre-insertion invariant.
Peel balls about arbitrary remaining centres, each time choosing radius
0 through R−1 with next layer at most δ times the ball, discarding that
layer and retaining the ball as a cell. Such a radius exists by the same
growth argument. There are no internal edges between retained cells.
Use singleton cells for discarded vertices. The two boundaries and the
triggers cost at most 2δm + m/a exceptions.

### Certifying crossings without knowing the blocks

Sample anchors independently at rate p = 1/(δa). Mark anchors exceptional,
at expected cost pm ≤ δm. In each sealed block also except everything
strictly after its last anchor, or the whole block if it has none. The
expected suffix length is at most 1/p by the geometric tail, since the
blocks were fixed before sampling. There are at most m/a sealed blocks,
so this costs at most δm.

For each nonanchor target prepare a sorted list of all anchors within
D-distance 6R+1. It suffices to orient the graph on anchors joining
pairs at distance at most 12R+2. Its log maximum degree (adding two)
is O(R(t+1)). By [batched set maxima](../batches/BUCKET_GRAPH.md) the expected
cost conditional on A anchors is O(A R(t+1)), hence O(m) on average.

We need one forecast per nonanchor row. A winner in a sealed block
forecasts its block's last anchor. An outsider forecasts the greatest
of the last anchors of sealed blocks with a crossing edge into it.
Ignore blocks without anchors, use blanks where necessary and ignore
first-boundary vertices. All these forecasts belong to the lists by
the diameter bound.

**Why only exponentially many records?** Encode the winner mask, the
first boundary mask, and the degrees in a forest with one tree
per block before removing triggers. Unary degrees with separators take
at most 3m bits. From the masks the decoder knows the bipartite graph
after first-boundary deletion. Find any acyclic subgraph on all remaining vertices with those degrees
(allow isolated vertices, no maximality requirement). It gives exactly the same partition. Indeed
in each prefix of the true seal order, followed by terminals in any order,
winner degree sum minus outsider degree sum is zero in the original
forest. Every possible crossing points outwards, so the replacement
forest has no crossing either. The degree sum inside each block forces
exactly size minus one edges, hence connectivity. The decoder never
needs the order of the blocks. Two more masks mark triggers and chosen
last anchors. Enumerate all bit strings, skipping invalid records.

Apply the [row lemma](../prices/CHAIN_PROBE.md#the-row-lemma) with a sufficiently
large constant budget per row. At most δm rows of the true record have
unresolved forecasts. Except those targets too. For a surviving crossing
b → x the comparisons now imply

    b < last anchor of b's block ≤ forecast of x < x.

This proves the claim about K and Z (using m/a + pm ≤ δm, since
(1+1/δ)/a ≤ δ). No query has required the true record.

## 2. Learn the overlap of two hidden partitions

Fix all hidden choices by deterministic tie breaking at the end of
preparation. Each possible order now has a fixed partition throughout
the remaining rounds, even as its posterior probability changes.

Fix any prior on orders. Condition throughout on all information learned
so far, including independent algorithm coins already used. Put
l = ⌈log a⌉, h = 4l and L = ⌈2h/δ⌉. Start with an empty public graph J.
At each of L rounds compute for every unordered pair

    c(x,y) = Pr[x,y in the same cell of K(P) | transcript].

Add to J every heavy pair, meaning c ≥ δ/a. Learn all directions between
vertices at J-distance at most 2h. Keep all earlier edges, even if their
probabilities fall. The sum of probabilities at a vertex is at most a,
so cumulative degree is at most L a²/δ. Orienting the power graph costs
expected O(m h log(2+L a²/δ)) per round by the same batched maxima
bound. The total is O(m log³(2+t)).

Stop **just before** a uniformly chosen round, independently of the
full execution. Take Q as an independent posterior draw at that time.
We bound a matching of pairs reversed between P and Q that lie in the
same cell in both partitions. The matching can be chosen after seeing
both orders.

* Light pairs contribute in conditional expectation at most
  Σ_light c² ≤ (δ/a) Σ c ≤ δm/2, by posterior independence.
* Heavy pairs contribute at most δm in expectation, by the following
  deterministic accounting on the full trajectory.

Fix the actual P and its cells. Let F be J with edges between different
true cells removed. This hidden graph only grows. Any reversed heavy pair
in one true cell is added to F this round and previously had distance
greater than 2h in F, since even the public graph's previous power was
oriented. Charge any matching of such pairs each round.

Use the potential summed over vertices x and radii i = 1,...,h

    floor(log |ball_F(x,i)|).

It starts at zero and never exceeds mh l. For a charged edge xy the two
old radius i−1 balls are disjoint, and both new radius i balls contain
their union. For positive sizes u,v,

    2 floor(log(u+v)) ≥ 1 + floor(log u) + floor(log v).

If the floors differ take the larger, and if equal the sum reaches the
next power of two. Thus summing the two endpoints' potential gains over
i telescopes to at least h−2l = h/2, losing only the old outermost
scores. The matching prevents double charging within a round. Total
charges are at most 2ml, hence at most δm on average over rounds.
This works even with a different Q drawn at each stage. We can generate
all these independent auxiliary draws without using them in the learner.

[Lean](../../LinearMatroid/AdaptiveBalls.lean) checks the integer potential
argument from the ball cardinality inequalities, including accumulation
over disjoint pairs and rounds. The graph, probability and matroid
arguments are written proofs.

## 3. Prediction and exact repair

Predict G(Q). In the hypothesised matching all pairs reverse, hence
are unresolved. Apart from at most |Z(P)|+|Z(Q)| pairs they are internal
in both partitions. The two worlds have identical marginal laws jointly
with the stopped transcript. Thus the prior expected misses are at most

    δm + 10δm + δm/2 + δm < 13δm.

For clarity about quantifiers, choose a uniform upper bound C on the
prior expected cost of this strategy, of order m log³(2+t). Use loss
misses/m + δ comparisons/C. For every prior there is a strategy of
mean loss at most 14δ. The finite minimax theorem gives a randomised
strategy with that bound on **every** order. Indeed repeated comparisons
can be cached, leaving only finitely many trees with rank-sized outputs
(fill unreachable branches arbitrarily). This gives both claimed bounds.

Now suppose on every m-label minor, including duals, we have such a D
with t ≤ O((B/m)^c), B ≥ n the original size budget and c fixed.
Then exact optimisation takes expected **O(n log³(2+B/n))** comparisons.
Use [fresh prediction repair](../repair/PREDICT.md), with at most three children
and conditional expected sum of sizes at most 31m/32. For α = 1/100,

    m log³(2+B/m) ≤ O(log³(2+B/n)) n^α m^(1−α).

By concavity the conditional expected sum of child sizes to power 1−α
is at most 3^α (31/32)^(1−α) m^(1−α), a strict contraction. Sum the
geometric series. The filters are exact, so this is Las Vegas.

## Applications

For a transversal presentation choose a fixed maximum matchable job
set. Every slot basis can be matched to it. Superpose a matching for
that basis and one for the chosen jobs. No alternating path can have
unequal edge counts, by maximal cardinality. Each nontrivial path
therefore changes endpoints on only one shore, so choose the desired
shore's matching independently on each path.

For two slot bases superpose assignments covering these same jobs.
The alternating paths pair their differences and toggling any path
witnesses exchange at both bases. Paths are vertex disjoint. Charge each
visited vertex v, including endpoints, ⌈log(1+deg v)⌉ bits, enough to
choose a neighbour or stop. Let B be n plus the sum of these tolls.
For m active labels take t = ⌈B/(δm)⌉ and join pairs connected by a
walk of toll at most t. From each start at most 2^t destinations are
possible, by decoding padded bit strings through the stop instruction.
At most δm paths exceed the budget. With O(n) incidences B = O(n).

This works unchanged on minors. Lift bases of (M/C)|U by adding the
same basis of C and the same completion outside C ∪ U (all intermediate
bases span C ∪ U). Exchanges between differing labels survive projection
because independence with the contracted prefix suffices. Complementing
bases swaps the two sides in the dual. Use the original graph for walks,
including through inactive vertices.

For directed linkage, use a resource for each vertex and a compulsory
job for every nonexit eligible at itself and its out-neighbours. Each
candidate start is a job eligible just at itself. Take the transversal
matroid on jobs and contract the compulsory jobs, which can all stay
home. An occupied start displaces its resident along an arc until an
exit is reached. Injectivity keeps these paths disjoint, and conversely
move residents along any such linkage, leaving others home. This uses
linear presentation size for sparse networks.

The general matroid question remains open. The proof uses the *same*
pair as an exchange at both bases. Two separate directed matchings,
even if both use short routes, do not directly give the squared
probability in step 2.

## Unions with strongly base-orderable operands

[An integral route argument](UNION_ROUTES.md#3-a-dense-incidence-variant)
allows ordinary base orderability and uses a weaker degree tail
condition for linear comparisons.

There is a useful extension beyond unit-capacity jobs. Let M be the
union of matroids N_i on supports S_i, extending by loops elsewhere.
An independent set can be partitioned into independent sets, one per
operand. Suppose each N_i is strongly base-orderable. That means any
two bases have a bijection for which swapping **any subset** with its
image preserves both bases. In particular common elements are paired
to themselves, since otherwise a singleton exchange duplicates an
element.

Write r_i for local ranks and d_x for the number of supports containing
x. With n ground labels use the budget

    B = n + Σ_x ⌈log(1+d_x)⌉ + Σ_i r_i ⌈log(1+|S_i|)⌉.

The same expected O(n log³(2+B/n)) bound holds, including minors and
duals at original scale. In particular we get **linear comparisons**
for bounded support sizes and O(n) incidences, regardless of overlap.
Large rank-one supports also work when their aggregate toll fits.
In the matching application this improves the degree charge on the
job side to one logarithm per job even for dense presentations.

To prove this, fix partitions of bases G,H into local independent
sets I_i,J_i. Extend these independently to local bases and use a
strong bijection in each operand. Think of extension entries as
vacancies, even if their labels occur as real entries on the opposite
side. We may swap any subset of pairs and then erase all vacancies.
Each resulting local set is independent since it is a subset of
the corresponding exchanged basis.

Draw an arc from each real I entry to its paired real J entry,
using a fresh private endpoint for each vacancy. Omit vacancy-vacancy
pairs. Real labels have outdegree one exactly on G and indegree one
exactly on H. So the paths starting at G−H must end in H−G or at
vacancies. Swapping along one path keeps internal real labels assigned
once on each side. If its endpoint were a vacancy, H would gain the
starting label without losing anything, contradicting maximality.
Thus these paths pair all differences, and each path gives a
symmetric exchange. Strong exchange is used because a path might
visit one operand several times.

In the label-support incidence graph a path traverses each real label
at most once across the whole family, and each support at most r_i
times. Encode the walk at a label by stop or a support, and at a
support by the next label. The total toll is at most B. The toll is
unchanged on reversal, since both endpoints pay. Threshold and lift
as for ordinary matching. This proof requires no procedure for finding
the paths from comparisons.
