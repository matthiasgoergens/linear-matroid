# One forest for a batch of matroids

[Forecasting the remaining gaps](../general/GAP_FORECAST.md) gives exact
deterministic O(n log₂(2+log₂(n+1)) + h) comparisons for submodular
greedy with answer code length h. A single matroid needs just n answer bits.

[Exact merging by marginal drops](DROP_MERGE.md) gives expected
O(n H log₂²(2HD)) comparisons for arbitrary submodular greedy
increments, with H = 1 + log* n and at most D ≥ 1 strict drops
per key along any chain. This avoids a dependence on copy counts.

[Iterating count repair](../repair/PRICE_ROUNDS.md) gives exact expected
O(n + k H log₂²(2H)) comparisons and a separate bound of n H^(1+o(1))
for k ≤ n H^c with any fixed c ≥ 0, H = 1 + log* n.

[Joint repair](../repair/JOINT_REPAIR.md) charges the linear term once across
all rows, plus a double times a triple logarithm per erroneous bit.

**Theorem.** There are n labels with one hidden strict weight order.
Give any finite family of matroids on subsets of them. Find **all**
minimum bases, unordered. Put b = log₂(2 + log₂(n+1)).
If the tuple of answers on this input has description length h
under any supplied prefix code, the expected comparison cost is

    O(n b + h).

The algorithm works on every order and has no knowledge of the
answers. Uncoded answers can use sorting. The family is specified
before the solve. As always, break ties by public ID and allow
arbitrarily expensive computation that asks no weight comparisons.

For K matroids and total rank R we can take

    h ≤ ⌈log₂ binom(n+R,n)⌉ ≤ n log₂(e(1+R/n)) + 1.

In particular **up to log n arbitrary matroids cost the same
as our present upper bound for one**, O(n log log n). Even with
many more matroids the worst-case cost is O(n(b + log₂(1+K))).
The log K term can be necessary. On blocks of K+1 keys request
every prefix size 1 through K as a uniform rank, taking the direct
sum across blocks for each size. Answers sort each block. With
full blocks, independent uniform orders require Ω(n log₂(1+K))
comparisons on average.

### Why just the counts suffice

Send the number of wins of each label. Enumerate any feasible tuple
of bases with these counts. Use true order positions as fictitious
costs. Each row has a unique minimum since each prefix has maximum
possible winner count under greedy, and a different basis falls
short somewhere. Equal column counts mean equal sum of row costs.
So **every row must agree**. The n counts sum to R, yielding the
bound by stars and bars. Equivalently apply [scan totals](../entropy/SPARSE_PROJECTIONS.md#1-compress-the-changes-to-a-basis)
with empty references. For a known prior use an entropy code to
replace h by joint output entropy plus one on average.

The same method applies if supplied guesses differ from the answers
in a total of J membership bits. Send the two vectors of total
insertions and removals. Encode J self-delimited, then the vectors
by composition rank in 2n bins. This gives

    O(n b + n log₂(1+J/n))

without knowing J. The [squared-error bound](BATCH_CORRECTION.md)
remains useful when errors are sufficiently sparse. For example
linear total squared error still gives linear comparisons there.
Here one large error count has only logarithmic effect on the rate.

## A single submodular problem

More generally take any known normalised submodular function f on
n labels. In the unknown order assign each i the marginal increment
x_i over its predecessors. No integrality or monotonicity is needed.
The same bound O(n b + h) holds given a code for x. Unlike the
[order-deficit bound](../packets/PACKET_GREEDY.md#1-a-submodular-comparison-bound),
there is no input distribution hypothesis. For the batch take f
to be the sum of the ranks, with absent labels treated as loops.
Then x is precisely the vector of counts, bijective with the tuple
of answers on the set of possible inputs. Use either output code.

### Finding the components without the order

Write g(S) = f(S) − x(S), subtracting the sum of the indicated
increments. Diminishing returns applied to a scan of S gives g ≥ 0.
Its zero sets, called tight, include every prefix and are closed
under union and intersection by submodularity. Put an arc j → i
for distinct labels if every tight set containing i contains j.
Then j precedes i. A set is tight exactly when it is closed under
these requirements. Indeed the intersection of all tight sets
containing i consists of i and its requirements. Take the union
of these intersections over members of the set.

Although the arcs depend on x, their **undirected components are
known without comparisons**. A cut U,V has no crossing arc exactly
when U and V are both tight, equivalently

    f(U) + f(V) = f(E).

Indeed the excess is g(U)+g(V). The test implies a direct sum.
For any S, submodularity gives f(S) ≤ f(S∩U)+f(S∩V).
Conversely the gain on adding S∩V to S∩U is at least the gain on
adding it to U. The latter equals f(S∩V), since the total gain on
adding V to U is f(V) and the remaining gain is at most
f(V)−f(S∩V). Enumerate all cuts passing the test to obtain exactly
the components. Thus the client can compute them with f alone.

For an interval bordered by prefixes A ⊆ B the minor on B−A has
function f(A∪S)−f(A) and slack g(A∪S). Its arcs are precisely the
induced arcs. A separating tight set T clips to A∪(T∩B), still
tight, and every minor separator lifts. Direct sum factors also
inherit the induced arcs since slacks add. Thus each step preserves
the invariant. In matroid terms we could instead take the union
of the fundamental exchange graphs of all row optima. Each row
individually inherits its induced graph at an interval cut and the
components of the union are the finest common direct sum partition.

### Sharing the split cost

Run the [split client](../general/SPLIT_CODE.md#the-client) once using these
components. In each current component bigger than the search height
H, request one more bit of every member's position among the sorted
anchors. Recurse by restriction to the earlier part and contraction
of that part for the later part. At full depth or size at most H,
put the component aside for a terminal sort. The disjoint terminal
sets are sorted once across the entire family.

To count transcripts, first send x by its code, determining the
arc graph. Take the [base-four potential](../general/SPLIT_CODE.md#counting-transcripts)
q on the anchor words with true position as a tie breaker. Choose
the first minimum spanning forest of the underlying graph with
cost q(i)−q(j) on arc j → i. A vertex may now be both a head
and a tail. Send for every vertex its **indegree minus outdegree**
in the forest, one sign and a unary magnitude with delimiter.
This costs at most 4n bits since the sum of magnitudes is at most
twice the edge count. The total cost is the dot product with q.
The first spanning forest with these imbalances must therefore be
the chosen one, even though the decoder knows no weights.

The same within-prefix gap separation shows this one forest preserves
components at every depth. Send a common prefix length in 0,…,H
per forest edge and a root bit per queried component. At most n
root bits suffice because at each of H levels every such component
has more than H labels. This costs at most

    h + 5n + n ⌈log₂(H+1)⌉

bits. The [discount simulator](../general/SPLIT_CODE.md#discount-a-completed-path-once)
uses this bound pointwise. In detail, enumerate all orders compatible
with the sorted anchors and group them by request transcript. Give
each transcript mass from its shortest valid description (one copy
only). These masses sum to at most one since the fixed-size suffix
follows a prefix code. For a code with missing answers mix in a
half-weight fallback on all feasible transcripts. This ensures
correctness off support. Finally the same sample of ⌊n/⌈log₂(n+1)⌉⌋
anchors gives O(n b) expected comparisons for sorting anchors and
terminal sets together, with no multiplier for the number of rows.

## Scope

This is a written proof. [Lean](../../LinearMatroid/JointForest.lean)
checks the tight-set characterisation and additive slack lemma for
natural-valued slack, and signed forest recovery. Related proofs
cover [clipping](../../LinearMatroid/PacketGreedy.lean),
[aggregate decoding](../../LinearMatroid/ScanTotals.lean) and
[split and search inequalities](../../LinearMatroid/SplitCode.lean).
[Tests](../../scripts/check_joint_forest.py) compare the union-graph client to
separate greedy computations and exhaust tiny decodes.

The client needs the family in advance. A hidden choice of matroid
cannot simply be included in the short code, since the simulator
has to know which label the client asks about next. The matching
[split barrier](../lower-bounds/CUT_BARRIER.md) still applies even to a single row
with a fixed answer. Removing the additive n b for arbitrary
submodular greedy would in particular settle the matroid question.
