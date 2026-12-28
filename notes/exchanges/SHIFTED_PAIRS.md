# Shifting a matching bounds the height of a triangular support

Fix a matroid and let D bound the shortest directed distances on
**all** matchings in **all** its fundamental graphs, including those
of minors. By [fans and staircases](../prices/HALF_GRAPH.md), D is uniformly
bounded on a minor-closed class excluding one of each.

**Robust matching theorem.** Take two orders P,Q and their respective
minimum bases G,H. In each fundamental graph keep only exchanges
whose order reverses between P and Q. Delete the same k labels in
both graphs. Suppose one surviving graph has maximum degree one.
Then at least

    |G − H| − (4D + 9) k

disjoint inversion pairs connect G−H to H−G inside components of
**both** surviving graphs. They can all be taken from the surviving
edges of the degree-one graph. No degree bound on the other graph
is needed. This removes the logarithm of k in the
[pair budget](PAIR_BUDGET.md) for fixed D.

We also get a height bound on ordered connected partitions without
any degree assumption. This includes the hidden blocks used in
[recursive comparison preparation](../general/FLOOD.md).

## The shift

For matched pairs (aᵢ,bᵢ), basis endpoint first, write i → j for
the exchange of aᵢ with bⱼ. Suppose that on the chosen indices the
off-diagonal arrows form a DAG. Every directed path has at most
D+1 edges, **even if it has all possible forward shortcuts**.

Indeed take a path 0 → 1 → … → m. Match aᵢ with bᵢ₊₁ instead,
for 0 ≤ i < m, and keep only these m pairs. From pair i we can
step to i−1 via the old diagonal. We cannot step to j < i−1
because aᵢ cannot meet bⱼ₊₁ by acyclicity. Thus the shortest
distance from m−1 to 0 is m−1 when m > 0. It follows that the
original indices split into D+2 levels by longest path ending
there. Each level induces just the diagonal.

## Apply the shift at the other basis

Contract common winners and delete common losers. Assume G is
the degree-one side. Restrict attention to the surviving reversed
G edges (xᵢ,yᵢ), with xᵢ in G, yᵢ in H. These are disjoint.
By [inversion matching](EXCHANGE_PACKING.md) at most k of the
original d = |G−H| pairs are lost in number. Put t = d minus the
number of retained edges, so t ≤ k. Discard both sets of t unused
labels by fixing them according to G in minor A and H in minor B.
Both minors on the retained labels have rank d−t. Call the surviving
reversed H components on these labels columns. Induced exchange
graphs suffice, since every connection lifts to the original graph.
Only pairs with endpoints in different columns are bad.

Write X,Y for the retained x and y labels respectively. As in the
[triangular test](TRIANGULAR_TEST.md), Y is a basis in **both**
minors. In A at X, every off-diagonal exchange xᵢ with yⱼ gives

    Q(yᵢ) < Q(xᵢ) < Q(yⱼ) < Q(xⱼ).

In this triangular order yᵢ replaces xᵢ over the span of earlier
pairs. Solving for xᵢ by its circuit in that prefix shows that in
A at Y its support contains yᵢ and otherwise only earlier y's.
The earlier labels alone cannot span xᵢ since they lie in the
closure of earlier X labels. Apply the shift to this graph at Y,
restricted to bad indices, and take its D+2 levels.

Colour the columns red or blue. Keep bad indices with x red and y
blue. Within one level list those indices by increasing P(x).
The support in A on the selected rows is diagonal. In B, if yᵢ
supports xⱼ it is in a different column, hence P(yᵢ) < P(xⱼ).
Since P(xᵢ) < P(yᵢ), the B support is strictly triangular in the
same list. In particular the diagonal is absent.

The [common-basis rank test](TRIANGULAR_TEST.md#a-rank-bound-for-two-contractions)
bounds this list by w, the rank of the restriction to the retained
labels minus d−t. In particular w ≤ t. This holds for every level
and every colouring. Independent fair colours keep one quarter of
the bad pairs in expectation. Thus there are at most 4(D+2)w bad
pairs. Including t proves the claim.

For unrestricted matroids this gives a necessary condition for large
loss. With m bad pairs and w positive, the switched support on those
pairs alone must have a directed path of at least
ceil(m/(4w))−1 edges. The shift turns it into a distance witness.
If w vanishes there are no bad pairs.

## Connected blocks instead of pairs

Partition an induced fundamental graph into connected blocks so
that all edges between blocks point forward in some block order,
from basis to nonbasis. The **longest** directed path in the block
graph has at most D+1 edges.

Take a path of m positive steps and choose a witnessing exchange
edge on each step. These already form a matching, since an internal
block receives at a nonbasis label and sends at a basis label.
In each internal block connect its receiving label to its sending
label by a simple path. It alternates and has odd length. Along
this path match the second edge, fourth edge, and so on, leaving
the two endpoints to their crossing matches. All the matches are
disjoint.

In the graph of pairs we can now walk backwards from the last
crossing match to the first. In each internal block the odd edges
of its path provide the steps. Number the blocks 0 through m.
Give a match the number of the block of its basis endpoint. Its
nonbasis endpoint has number at most one more. Thus an arrow of
the matching graph can decrease the number by **at most one**,
by the forward block condition. The distance is at least m−1.
This proves the bound including singleton end blocks.

For example, the closed and terminal blocks of the hidden plan in
[FLOOD](../general/FLOOD.md#1-the-hidden-plan) can therefore be grouped in
D+2 layers, each a direct sum after projection onto that layer.
Any further partition into connected blocks inside each block,
with internal crossings forward, has the same global bound after
flattening in lexicographic order. This concerns refinements in one
fundamental graph. The comparison recursion can switch bases. Even
in one graph, bounding paths in a flat partition does not by itself
bound the number of recursive refinements.

## Checks

[ShiftedPairs.lean](../../LinearMatroid/ShiftedPairs.lean) proves the
shift into a shortcut-free pattern, the longest-path layering and
the fair-colour bound from the capacity of each triangular test.
The [rank test](../../LinearMatroid/TriangularTest.lean) is separately
checked on its rank-scan hypotheses. The translation from matroid
supports to those hypotheses and the connected-block extension
are written proofs.
