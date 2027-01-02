# Move each row just past its third improving neighbour

[Deadline trees](DEADLINE_TREE.md) let a row use another as a predecessor even if their original prices run the wrong way.

Fix a matroid, a reference basis B of rows, and a strict price order.
Minimise, writing G for the answer, X = B−G and Y = G−B. The
outsiders are the columns. An active neighbour of row x is a column
y cheaper than x with B−x+y a basis.

**In expected O(n) comparisons we can certify a subset of Y and
a subset of X on every input.** The following describes exactly
which columns the first pass certifies. Move each row earlier to
immediately *after* its third cheapest active neighbour, keeping
its old position if it has fewer than three. Leave columns fixed.
Return every column winning in this new order. The second pass is
the same in the dual with reversed prices.

The point is that three improving neighbours suffice to pose a
potentially difficult optimisation problem. The algorithm only solves
a two-neighbour instance. There is no assumption on the graph of
changed labels, and the two passes need no candidate optimum.

## One solve and unweighted exchanges

Compute the first three active neighbours of every row by three
batches of [shared minima](../../THEORY.md#verification-and-sampling),
comparing against the row and omitting earlier returns.

Give each moved row the price of its third neighbour. Break these
new ties with rows **before** the column, ordering rows publicly.
All comparisons in this order use at most one original comparison,
since we know the label supplying each new price. Each row now has
at most two improving neighbours. Maximise in the dual with the
outsiders as reference basis. The [two-forest algorithm](../graphic/HIDDEN_FRAME.md)
at rank loss zero gives the exact answer in expected O(n)
comparisons. Complement to obtain a primal basis A.

Report every column in A. For each other column y report it if
some row x in A tied to y has A−x+y a basis. We know the tie
groups from the lists, and all exchange tests are free.

**Why this recovers the other tie order.** Let P be the labels
strictly cheaper than y under the new weak prices. The rows that
moved to y's price are outside P. Greedy putting y first in its
group takes it iff y raises rank over P. The part of A in P spans
P. Thus if y is absent from A, its fundamental circuit meets A−P
exactly when it raises rank over P. No dearer member can occur by
optimality, so such a member must be a tied row. The same A works
for every group. No sorted list of the groups is required.

Since P contains all original predecessors of y, every report is
a true winner by diminishing returns. This also explains the limit
of the trick. An unreported column might win when rows return to
their original prices.

## How many changes can it miss?

Draw a graph on X and Y using exchanges **at G**. For the forward
bound retain an edge xy if

* G−y+x is a basis, and
* at B, x has at least three neighbours strictly cheaper than y.

For the reverse bound use the same feasibility test but require
that at B, y has at least three neighbours strictly dearer than x.
All counted neighbours are improving by optimality at G. Denote
the two maximum matching sizes by f and b.

**Theorem.** The forward pass misses at most f members of Y and
the reverse pass misses at most b members of X. In particular the
answer is exact if both graphs are empty. In general let

    H = 1 + log* n,    L = H log₂(2H).

Expected O(n + (f+b)L log₂(2L)) comparisons suffice for an exact
answer, plus any cost of choosing B. Neither matching is computed.

Indeed let J be the conceptual optimum putting columns first within
ties. No new column wins, so J−G consists of rows in X. Apply the
[feasible inversion matching](EXCHANGE_PACKING.md#a-feasible-inversion-matching)
at G between G−J and J−G. Each missed column y is paired with
a different x in X exchangeable at G that moved ahead of y.
A tie with y would put x *after* it. Thus the third neighbour
of x is strictly cheaper than y. This proves the first assertion,
and duality proves the second.

Toggle just the reported memberships in B. The resulting mask has
at most f+b errors. Apply [repair](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
with the [general solver](../general/FUTURE_TREES.md). One can also
contract the certified winners and delete the certified losers first.
The size of a vertex cover in either graph is a valid substitute for
its matching size. Any fixed number of different passes with different
references may pool their true certificates.

## A dense example where the tie step matters

Over the rationals take [I | A] with arbitrarily many diagonal blocks
of size three. Let A be block lower triangular. Each diagonal block
is the identity plus the all-ones matrix, every block below it is
arbitrary, even completely dense. Put all columns before all rows.
Within each shore order blocks by **decreasing** block index, with
arbitrary strict prices inside each block.

All columns win by invertibility. Row i (using block indices) touches
only columns in blocks j ≤ i. Its first three choices are exactly
block i. At the optimum, the coordinates of row i are given by the
corresponding column of the block lower triangular inverse. Thus
every exchange partner has index j ≥ i, and at most two original
neighbours are cheaper than this partner. In reverse, column j has
its three dearest original neighbours in block j, and every partner
at G has index i ≤ j. Again at most two original neighbours are
dearer. Hence f = b = 0 even with quadratically many active edges.

The solve putting rows first misses the last column of each block.
Indeed later-index blocks are already spanned when a block starts.
Modulo them the first two columns are independent, and the three
unit rows before the last column complete the rank. The tie tests
recover all those missing columns simultaneously.

## A genuine obstruction

Use one binary row coordinate e₁, three more e₂,e₃,e₄ and columns
e₁+e₂, e₁+e₃, e₁+e₄, e₂ in that order, before every row.
All four columns win. The first row is promoted just after the
third column, making the fourth dependent. No other row is moved.
Thus even an instance with at most three active neighbours per row
can lose a column in the forward pass. Direct sums repeat the loss.
The problem is that movement past a **non-neighbour** at B matters
at G.

[Lean](../../LinearMatroid/ThirdDeadline.lean) proves the tied exchange
equivalence for arbitrary weakly optimal bases and the certification
implication for earlier prices. The two-forest call, matching reduction
and examples above are written arguments. A [binary check](../../scripts/check_third_deadline.py)
compares the exchange test to both greedy orders and constructs the
promised matching by augmenting paths. It uses sorting as an oracle.
