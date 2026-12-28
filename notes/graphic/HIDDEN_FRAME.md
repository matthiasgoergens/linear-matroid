# Finding a graph inside the weight order

[Predecessor forests](PREDECESSOR_FOREST.md) allow arbitrary known
cheaper labels in the two-endpoint test. Even when rows are
dependent the output list contains every winner.

Give a matroid M on n labels, a basis B called the rows, and a strict
weight order accessible by comparisons. Minimise. Put

    L(x) = { b in B : b cheaper than x }.

**Theorem.** Suppose there exists a quotient N of M on the same labels,
losing at most d ranks, such that for each outsider x there are at most
two rows Tₓ with

    x ∈ cl_N(L(x) ∪ Tₓ).                                      (1)

For fixed d, expected O(n) comparisons suffice to find the exact optimum
of M. Neither N nor the Tₓ are supplied. Both may depend on the entire
order. There is no field assumption. For a given budget d the algorithm
always returns an exact answer or reports failure, and never fails under
the promise. Structural operations, including rank queries, are free.

Here quotient means that every spanning relation in M holds in N.
At d = 0, (1) says each outsider can improve on at most two members of
B by a single exchange. The fundamental circuits can still be huge.
The same theorem applies in the reversed dual. One can also make
comparisons to choose B first and add their cost.

In particular take a matrix [I | A] over any field. Specify just the
entries A(b,x) with x cheaper than b. Suppose they agree with a matrix
of rank at most d plus a matrix with at most two nonzeros per column.
Project the representation modulo the image of the low-rank matrix
to obtain (1). This extends the [ordered matrix result](../layouts/ORDERED_MATRIX.md)
to an unknown approximation in the given basis coordinates. In the
binary case the sparse part describes a graph. Inactive entries can
be arbitrary, even adversarial.

We give two finishes. The first uses just **two minimum spanning
forests** after preparing the supports. The second uses matroid
contraction directly and permits some discarded rows to serve as
known cheaper predecessors. Neither uses a solver for general matroids.

## A query on each column

Let R be any spanning row set of nullity h in a current matroid P.
For every other x find a smallest set of at most k rows spanning x
together with the cheaper rows, or report that none exists. We can
restrict attention to expensive rows when choosing this set.

In the dual of P restricted first to R ∪ {x}, of rank h+1, let Y
be the expensive rows. A set T ⊆ Y works iff x **raises** dual rank
over Y − T. This follows by taking complements in the dual rank
formula. Find a basis of Y, remove it, and repeat on the remaining
rows, for k+1 disjoint layers. Empty layers are allowed. Let Q be
the union. For every T of size at most k,

    cl_dual(Q − T) = cl_dual(Y − T).

Indeed an untouched layer still spans everything outside Q in Y.
It suffices to search subsets of Q, since deleting other rows
cannot affect this test. All of Q is known to be expensive.

To grow a layer, take the dearest row outside its current span among
rows not removed in previous layers. If absent or cheaper than x,
stop this layer. Otherwise insert it. Batch the choices for all x by
[set maxima](../../THEORY.md#verification-and-sampling). The expected cost
is O((k+1)(h+2)n). No order among all the rows is learned or needed.

## Finding a bounded set of contractions

Put K = 2(d+1). Start with A empty. In M/A use the query above with
row set B and budget K. If any columns fail, add the **cheapest**
failing outsider to A and repeat. A column once covered stays covered,
since contraction preserves spanning. Thus the additions are in
increasing order. Stop with failure if a (d+1)st addition is needed.

To see the bound, the defect

    Δ(S) = r_M(S) − r_N(S)

is nondecreasing from zero to at most d. Indeed every rank increase
in N is also one in M. Just before adding x, consider

    S = A ∪ L(x) ∪ ⋃ { T_y : y ∈ A ∪ {x} }.

These sets, used only in the proof, include the preceding set with its
new column adjoined. At most K rows beyond L(x) were included. Therefore
x raises M-rank by failure of its test, and cannot raise N-rank by
(1). Each addition spends a unit of defect. The query uses h ≤ d.

At termination write Uₓ for the learned minimal supports, of size ≤ K.
We can trim them to size two by contracting at most 2d(K+2) rows.
To prove this let J = (N/A) restricted to B. Its nullity is at most
2d because N has lost at most d ranks and we contracted at most d
more. For any b in Uₓ − Tₓ, minimality and exchange give

    b ∈ cl_{M/A}(L(x) ∪ (Uₓ − b) ∪ {x}).

Transfer this to N/A and replace x by its hidden explanation. Thus
J has a circuit through b with at most K+2 rows dearer than x,
including b. In particular b is among its K+2 dearest members.

In a matroid of nullity t, the union of the first k dearest members
of *all* circuits has size at most kt. In the dual take a maximum
basis, delete it and repeat k times. Each original circuit is a dual
cocircuit. Its dearest surviving member belongs to the current basis,
since all dearer surviving elements lie in the old complementary
hyperplane. This proves the bound even when fewer than k survive.

Consequently one row set Z of size at most 2d(K+2) covers all the
extra endpoints Uₓ − Tₓ. We need only find **any** Z of that size
leaving |Uₓ − Z| ≤ 2 for each x. Search for it without comparisons,
reporting failure if none exists. Contract A ∪ Z. In the resulting
matroid P, R = B − Z spans, has nullity h ≤ |A|, and the named sets
Uₓ − Z work with the cheaper remaining rows. All of these properties
hold whenever discovery succeeds, even without the original promise.

After either finish below the optimum on the free labels lifts to a
subset of the original optimum by diminishing returns. Complete it
by repeatedly taking the cheapest label increasing its rank, at most
|A|+|Z| times. This works because contracting a subset of the optimum
preserves the rest of that optimum. The entire discovery and recovery
cost is O((d+1)³ n) expected comparisons.

## First finish, independent rows

First assume R is a basis. In the actual fundamental support of x,
the expensive rows are a subset of the named ones. Check the named
rows for exchangeability and compare them to x to learn exactly these
expensive endpoints. No endpoint means x loses. Make a graph on R and
one root vertex. Each row is an edge to the root. Each outsider with
two endpoints joins them, and one endpoint gives an edge to the root.

Compute a minimum spanning forest F. Keep F in a second graph.
For every nonforest edge e, its endpoints have a path in F of cheaper
edges. If that path contains the root, discard e. Otherwise write
V for the path vertices and D for its edges. Put e back as an edge
from one of its endpoints to the root precisely if

    r_P((R − V) ∪ D ∪ {e}) = |R|.                               (2)

Return the minimum spanning forest of the second graph, retaining
the original labels. These two calls cost expected linear comparisons
by the [spanning forest algorithm](LABEL_FILTER.md) or ordinary
randomised MST. Path and rank calculations require no comparisons.

### Why two forests work

Check every cheap prefix. Contract its row labels. For each outsider
in the prefix all its unnamed fundamental rows have now disappeared,
since they were cheaper than that outsider. Its remaining fundamental
support is exactly its endpoints less the contracted rows. Indeed
contracting part of a basis simply removes those coordinates from
the support. One can equivalently keep the contracted vertices joined
to the root for graph connectivity.

Rank now adds across components away from the root and the remaining
vertices of the root component. Sets supported on disjoint parts of
a basis are independent across parts, since adjoining each entire
part gives additive ranks. The root component contributes all its
vertices other than the root, counting the contracted rows back in.
Follow a tree from the root, using exchange to span each new vertex
from its edge and the preceding vertex.

In a root-free component on m vertices, the edges of F in the prefix
give a tree and have rank m−1. Each new vertex in a tree traversal
has an edge involving that fresh basis coordinate. The only possible
extra unit of rank comes from a nonforest edge independent over that
tree. For each e the test reduces to its fundamental cycle. Peel tree
leaves off the cycle, since each such leaf edge raises rank by one
even with e present. The remaining cycle uses just its path vertices.
Contracting all other rows has no effect on its rank after contracting
the cheap rows, by disjoint support. Thus (2) tests exactly this extra
unit. The path is the same at every prefix containing e.

The second graph joins exactly those root-free components gaining
this extra unit to the root. In an already rooted component any extra
edge to the root is harmless. Hence all prefix ranks agree, proving
equality of greedy answers. No representation of the original matroid
by either graph is claimed.

### Redundant rows by parallel replacement

For spanning R of nullity h take the cheapest basis C of the row
restriction. The omitted rows Z = R − C can be found by h steps
of maximum greedy in its dual. Each prefix of C spans the corresponding
prefix of R.

Make a model P' on the same labels. Keep the rows and the outsiders
whose named sets avoid Z unchanged. For each remaining x, in P/Z
test whether the cheaper C rows alone span x, by the batched query
with budget zero and row nullity at most h. On success replace x by
a loop in the model. Otherwise there must be one remaining endpoint
b in C. Replace x by a parallel copy of b. These are ordinary deletion
and extension operations with a known rank oracle.

After contracting Z, P and P' agree on all prefix ranks. In the loop
case the replaced element adds nothing over the cheaper rows. In the
other case x and b span each other over those rows by exchange.
Thus replacements can be made simultaneously within each prefix,
including in the presence of all other outsiders.

In P' with Z deleted, C is a basis and the two-endpoint promise
holds because cheaper C rows span cheaper R rows. Apply the two
forests to get its optimum F. In P'/Z the optimum is contained in F
by diminishing returns. On F alone its corank is at most h, so use
at most h dual greedy steps. The result is also the optimum of P/Z
by prefix equality. Complete to the optimum of P by at most h greedy
steps as before. This costs expected O((h+1)n) comparisons.

## Second finish, keeping former rows

Here is a separate direct proof. Maintain a spanning row set R of
nullity h, a privileged set Q containing R, and at most two named
rows per nonrow x. Initially Q = R. We require

    x ∈ cl(cheaper labels of Q ∪ named rows of x).

A former row in Q − R may have at most one named row. The distinction
matters. Moving a row to the outside must preserve its use as an
implicit cheaper label in other explanations.

### Pivot

Choose h+1 rows such that no outsider names two of them. Removing
these rows lowers rank. Trim to an inclusion-minimal rank-lowering
set V, so H = cl(R − V) is a hyperplane excluding every member of V.
Among V and all outsiders naming a member of V take the cheapest
label x outside H. It wins. Indeed every earlier label is in H by
induction in true order. This was tested directly for candidates,
and for other outsiders follows from their explanations. The
induction costs no comparisons.

If x is a row, contract it and erase it from all named sets and Q.
Otherwise let b be the one row of V named by x. Its other endpoint
if present, and all cheaper privileged labels, lie in H. Thus b is
essential and is spanned by these labels together with x. Contract
x and remove it from Q if present. Move b out of R but keep it in Q.
Since b is dearer than x, it can name just the other endpoint of x,
if any. This also proves the new rows span. Nullity stays h.

For each remaining y naming b, if y is later than x substitute that
same other endpoint for b, if any. If y is earlier, simply drop b.
Indeed y and its explaining labels except b belong to H, so if it
needed b, exchange would put b in H. Each update preserves the
size limits. Nothing needs to change for an outsider that used b
implicitly, because b remains privileged.

At rank r ≥ n/16 there are at most 2n incidences and at least half
the rows have degree at most 64. Each selected low-degree row rules
out at most 64 others. Thus we can perform a pivot using O(h+1)
comparisons unless |R| ≤ 130(h+1), in which case n ≤ 2080(h+1)
and we may sort. Repeat until the rank is small or the solve finishes.

### Compression and sampling

When r < n/16, sort if n ≤ 16h, and return immediately at rank zero.
Solve just Q on a scratch copy. Every outsider there has at most one
endpoint. Group each row with the labels naming it. Choose the h+1
smallest groups for each pivot. No endpoint migrates to another group,
since a pivot has no second endpoint. One group disappears and its
uncontracted labels have empty supports. Such labels remain explained
by earlier privileged labels.

The total cost is O((h+1)|Q|). In round j starting at zero, the
largest chosen group has size at most the (h+1+j)-th smallest
original group size. These bounds sum to at most |Q|. Now retain
only R and the scratch optimum in Q, deleting the rest. Each deleted
label is spanned by earlier retained labels, so all prefix spans
and support promises persist. The retained count is at most 2r+h.

Sample the unprivileged outsiders independently at rate one half.
Recursively solve the sample together with Q. Keep all of Q and
each outsider not spanned by cheaper labels of the sample solution.
The [usual filter](../../THEORY.md#verification-and-sampling) takes expected
linear comparisons. Every true winner survives. For each outsider the
test is independent of its own sampling coin by greedy prefix spans,
and the sampled survivors are sample winners, so the expected number
of surviving outsiders is at most 2r. Solve the retained restriction
recursively. Both restrictions preserve Q and all needed explanations.

The two expected child sizes sum to at most

    n/2 + 5r + 3h/2 ≤ 29n/32.

Here n is the size at sampling before compression. The preceding
pivots only decreased size. The geometric bound gives expected
O((h+1)n) comparisons and almost sure termination.

## Scope and checks

[HiddenFrame.lean](../../LinearMatroid/HiddenFrame.lean) proves monotonicity
of quotient defect, the unit charge for a failure, endpoint exchange
in the quotient, both pivot updates and the sampling budget. The dual
layers, graph proof, construction of the algorithm and full cost
composition are mathematical arguments.

[scripts/hidden_frame.py](../../scripts/hidden_frame.py) discovers the supports, restores
contractions and implements parallel replacement.
[scripts/context_frame.py](../../scripts/context_frame.py) runs the two forests.
[scripts/ghost_frame.py](../../scripts/ghost_frame.py) implements the direct pivot proof.
The prototypes scan sets instead of efficient batched extrema.
The tests check correctness, not the comparison bound.

    python3 -B scripts/context_frame.py
    python3 -B scripts/ghost_frame.py
    python3 -B scripts/check_hidden_frame.py

This is an order-dependent sufficient condition. We have no way to
choose a suitable reference basis in linear comparisons on all inputs.
For example take the balanced uniform matroid of rank r with all
outsiders cheaper than B. Pick s = ⌊r/3⌋ outsiders. Together their
named rows fit inside r−s rows. The union of these r labels has rank
r in M but at most r−s in N. Thus d ≥ s for this B, even though
ordinary selection solves the instance in linear comparisons.

[Hidden sweeps](../exchanges/HIDDEN_SWEEP.md) extend the discovery argument to bounded-width row graphs and pools of earlier columns.

[Pool pivots](POOL_PIVOT.md) combine hidden quotients with certified parents at arbitrary depth.
