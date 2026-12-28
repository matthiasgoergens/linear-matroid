# Deterministic MST with no approximate queue at runtime

The search has three instructions. Compare two named edges, grow
along a named edge, or stop and save a named set of edges. A table
chooses the instruction. Even the program that builds the table can
work entirely from these rules.

This gives deterministic O(m+n) **total RAM time** with comparable
weights, including preprocessing. It is a theoretical algorithm. The
tables are huge. For a much simpler direct search see
[pairing full arrays](MST_FLUSH.md). That algorithm still makes
approximate priority choices. Here it only proves that the table
builder succeeds within budget.

The starting point is the [Pettie–Ramachandran reduction, §§3–5](https://web.eecs.umich.edu/~pettie/papers/jacm-optmsf.pdf).
We use [Khanna–Putterman–Song, Theorem 4.1](https://arxiv.org/pdf/2611.31187)
for **comparison depth** on small graphs. We need no time bound for
their certificate procedure. The two Prim passes below specialise the
classical Fredman–Tarjan approach described in PR §2.3.

## Why a bigger table helps

[Our first version](MST_RUNS.md#eliminating-even-the-run-structure-at-execution-time)
enumerated whole strategies. Instead solve one history at a time, in
reverse order of length. The number of histories is only

    2^O(r² log r)

for pieces of at most r vertices. This allows r of order
(log n)^(1/3). After the pieces are contracted there are so few
vertices that we can afford O(log log n) work per vertex. One
truncated exact Prim pass then makes even O(log n) affordable.

Take r = 2^k with k the least nonnegative integer such that
L = r³ ≥ ceil(log₂ n), using r ≥ 2. Here n is the vertex count of
the original graph. Build once for all smaller piece sizes needed in
recursive calls. The sum of construction costs is n^o(1) since
r² log r = o(log n). Use local size parameters in each call and
process components separately. Ignore isolated vertices.

## The exploration table

Use the [local game](MST_RUNS.md#searching-from-one-vertex) with
ties broken by edge ID. Predeclare vertices of degree greater than
r dead. Stop growing at r vertices including the start, on reaching
a dead vertex, or on exhaustion. The last vertex need not be scanned
when the search stops. At most R = r² IDs are exposed.

* Number fresh edges consecutively. Each announcement gives the new
  count, IDs newly internal, and the stop status. The introducing
  vertex is implicit. A growth ID must become internal. Keep weights
  of all previously exposed IDs available for comparisons.
* A comparison has the replies consistent with the strict order so
  far. Growth can use any still crossing ID. Allow all structurally
  possible announcements, independent of weights. It suffices to
  track batches of at most r new IDs and remove any subset of the
  current boundary including the growth ID. There is no need to
  recognise simple graphs or guess the unexplored graph.
* After stopping, further comparisons are legal. A proposed output
  of at most floor(s/32) surviving IDs, for s total exposures, passes
  if every other surviving edge dominates the growth path from its
  introducing vertex to **each later vertex** in every consistent
  total order. Enumerate the orders to check. This protects even
  boundary edges at an unscanned final vertex by applying the test
  to the earlier endpoint. No unchecked output is legal.

Try integer comparison rates c = 1,2,... until all initial batches
win. Allow at most c(R+1) comparisons, and enforce **c(s+1)** at
each output. The latter matters when many pieces are tiny. Allow
r−1 growth steps and one output. At a history retain any legal
move for which every reply wins with one less step available. Only
verified outputs have no replies. At zero steps the history loses.
The [array pairing proof](MST_FLUSH.md) supplies a constant c for
every r, even with arbitrary stale subsets. Its packet log and
emitted weights are absent from the game.

Why does the history bound hold? There are O(R) actions with
O(log R) bits each, except for the final output mask, which takes
R bits. Write newly internal IDs as lists with separators. Each ID
appears at most once in these lists. Writing a full mask at every
step would give a wasteful bound. Every history has a unique parent,
so even a recursive search trying every move and reply once per
history has the claimed cost. Enumerating up to R! orders per check,
all output masks, or multiplying by any polynomial in R preserves it.

At runtime a **single** stale mask fits in a word. Use it, the new
count and stop status to index a direct transition array per growth
node. Even a factor 2^R times a polynomial is affordable. Construct
the mask by consuming per-endpoint lists of exposed IDs on arrival,
including at the last vertex. Use the contracted label for dead
endpoints. Clear touched lists between searches. Charge each ID
once, each growth once and each returned exception once.

## The other table

Apply the same backward induction to exact MSF on each simple graph
of at most r vertices. Moves compare local edge IDs or return a
forest checked by Kruskal on every consistent order. Try increasing
linear depth budgets in the actual number of edges plus one. KPS
bounds the first successful rate by a constant. There are 2^O(R)
graphs and again at most 2^O(R log R) total work. Enumerating entire
decision trees here would lose the improvement. As in the
[piece reduction](MST_RUNS.md#from-pieces-to-total-time), compress
parallel edges, index by an adjacency word and initialise only
touched handles.

## Two exact Prim passes for the residual graph

In one connected call with m ≥ 1 edges and n vertices, the residual
has at most m edges and v ≤ (2m+n)/r ≤ 4m/r nonisolated vertices.
Use that call's r and L. Keep the cheapest crossing edge per outside
vertex in an ordinary Fibonacci heap. Insert and decrease-key have
constant amortised cost. No approximate operations are needed.

1. Start Prim at an unmarked vertex. Count incident edge records
   scanned in this search. After each full adjacency scan, **before**
   extracting, stop if the count has reached L. Otherwise stop on an
   empty heap or take the exact minimum. On reaching a previously
   marked vertex stop immediately without scanning it. Mark all
   newly visited vertices at the end of the search. Repeat until all
   vertices are marked. Discard unfinished heaps and clear touched
   handles in time linear in insertions.
2. Contract the chosen edges, discard loops and isolated vertices,
   and run ordinary exact Prim to completion on each component.

Every extraction is safe by the cut around the current new vertices,
including an extraction that attaches to an older tree. Each scan
is charged once. There are at most v extractions since each reaches
a fresh nonroot or ends a search by attachment, charged to its root.
At extraction time the heap has fewer than L entries, even when
the final scan overshoots by an arbitrary amount. Thus the first
pass costs O(m + v(1+log L)) = O(m).

A search ending by attachment creates no new component. Exhaustion
leaves no boundary. Each remaining component therefore has a search
that spent at least L incidences. There are at most 2m/L such
components, so the second pass costs O(m + (2m/L) log n) = O(m).

## Putting it together

The [cut proof and candidate count](MST_RUNS.md#from-pieces-to-total-time)
apply unchanged. Keep local forests, the residual forest and the
saved edges. At most 2m exposures mean at most m/16 saved edges.
The candidate graph contains the true MST. Two Borůvka rounds leave
at most 5m/16 edges if any work remains. This pays for all recursive
calls by a geometric sum.

[Lean](../../LinearMatroid/FrontierGame.lean) verifies backward induction
for arbitrary finite move and reply lists, safety along all legal
plays, and the logarithmic cost arithmetic given the scan counts.
The graph instantiation, history encoding, asymptotic estimates and
RAM implementation are written arguments. The table construction
removes approximate queues from execution and preprocessing. The
existence proof still uses one-sided approximation.
