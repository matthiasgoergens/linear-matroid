# Deterministic linear comparisons for two heaps with transfers

[Selective meld](SELECTIVE_MELD.md) lets the winners on one
side compete with the losers on the other. This handles arbitrary
trees of direct sums and free products at linear comparison cost
above uniformly linear leaf solvers.

**Update.** [Submodular tables](../structure/TABLE_RANK.md) extend the comparison
theorem to any fixed number of ordered heaps with adjacent transfers.

Let G be the class generated from loops and coloops by direct sums,
ordinary truncation and dual truncation, in any order. This is the
[two-heap question](../structure/QUOTIENTS.md#3-a-concrete-next-problem-using-two-heaps).
It includes laminar matroids and their duals and is
[incomparable with interval quotas](MELD.md).

**Theorem.** One can find an optimal basis of every member of G in
O(n) worst-case deterministic comparisons. There is no bound on
alternations, number of melds, or height. No soft heap is needed.
Only weight comparisons are counted. Break ties by label throughout.

Minimise. Keep disjoint bags W (winners) and D (losers).

* A coloop starts in W and a loop in D. Meld like bags at a direct sum.
* A cap k keeps the cheapest k winners and demotes the rest to D.
* A promotion q moves the cheapest q losers to W.

Clip all requests to what is available. Only the final partition
is requested. Winners may move back and forth arbitrarily often.
A cap replaces rank r(X) by min(r(X),k). A promotion replaces it by
min(r(X)+q,|X|), by duality. Applying these formulas to every cheap
prefix proves the rules by taking consecutive differences.

## 1. Compress a path by three runs

Fix a path with incoming sizes w,d. Along it there may be any
transfers and side arrivals. Evaluate each side subtree locally,
so its arrivals are already separated into winners and losers.
Sort **only the local labels** together. We claim that four fresh
classes and two gates suffice for the entire path, without comparing
anything to the incoming bags.

For a fixed prefix of the local labels let x,y count incoming W,D
items also in the cheap prefix of the combined order. Write f(x,y)
for the resulting number of cheap winners. It has the form

    min(x+a, x+y+b, c).

Start with a=b=0, c=w. A meld contributing u cheap winners adds u
to all coefficients. A cap lowers c to min(c,k). A promotion adds
q to all three and then caps the new b at the number of cheap local
items present, since the total cheap population is x+y plus that
number.

The canonical coefficients are

    b' = f(0,0),       a' = f(0,d),       c' = f(w,d).

Indeed each is at most its raw coefficient. Conversely f(x,y) is
at most each of x+y+b', x+a', c' by monotonicity and unit growth.
This proves exact interpolation.

Run the path on three artificial inputs, putting respectively none
of the incoming items, only the incoming losers, or all incoming
items before all local labels. Put the remaining incoming items last.
For this calculation supply the incoming bags as independent fresh
coloops and loops. These runs need not be attainable orders of the
actual input subtree. They compute b',a',c' for every local prefix.

The three increments at a local item in the order b',a',c' are
nonincreasing bits. They are rank increments in the same auxiliary
matroid over three nested predecessor sets. Partition local labels
according to the four possible patterns

    A = 111,    U = 110,    V = 100,    R = 000.

Let q and k be a',c' at the empty local prefix. Then q ≤ d and
k ≤ w+q. Replace the entire path as follows.

1. Insert U in W and V in D.
2. Promote q, then cap at k.
3. Insert A in W and R in D.

Using capital letters also for the corresponding cheap counts,
this returns

    min(x+U+q, x+y+U+V, k) + A.

This is exactly the interpolant since b'=A+U+V, a'=q+A+U,
c'=k+A. Thus every prefix count, hence every label's final status,
is preserved for the actual order. We use this replacement only
on the order just processed. Its matroid may differ on other orders.

## 2. Bound the number of fresh classes

Use a binary expression with unary gates. Fix B=1024. Sort directly
if n ≤ B. Otherwise keep the skeleton of subtrees of size greater
than B. Each of its t terminal subtrees has at most 2B labels.
Sort those labels and replace the subtree by its two output classes.
There are t−1 binary branches, which are just melds.

Along each maximal unary stretch of the skeleton, gather steps from
bottom to top until the number of side labels reaches B, then start
again. Each chunk has at most 2B local labels. Include any last
nonempty stretch of operations even with no fresh labels. There
are at most 2t−1 stretches including the one above the last branch.
Apply the path replacement to each chunk.

All local sorts use disjoint label sets. Everything after a local
sort can use integer ranks within that sort and dummy tags, even if
a stretch has many operations. With h chunks, F nonempty fresh
classes and L remaining gates,

    Bt ≤ n,    Bh ≤ n+2Bt,
    F ≤ 2t+4h ≤ 14n/B,       L ≤ 2h ≤ 6n/B.

Each fresh class is sorted and consists of clones in the compressed
expression. Indeed it enters together in a single bag, and later
operations preserve symmetry under its permutations.

## 3. Round towards fewer winners

Orient the original problem so its rank r is at least n/2, by
dualising and reversing the order if necessary. Compress that
orientation. Pad each fresh class at its expensive end to a multiple
of four with dummy labels dearer than every real label. In the
**exact padded** expression keep caps as absolute caps k and
promotions as counts q. Restriction to the real labels gives exactly
the compressed matroid, by the rank formulas. In particular padded
rank is at least r.

Compute all exact padded bag sizes without comparisons. Convert
each cap to the number p of demotions it actually performs in this
padded expression. Make a second expression on the same labels.

* Round each p **up** to a multiple of four.
* Round each q **down** to a multiple of four.

Use move counts in this second expression and clip at execution.
For every common strict order, its winners are a subset of the exact
padded winners. Indeed if S ⊆ W before a demotion, surviving the
larger request in S requires at least that many dearer winners
there, hence enough in W. At a promotion the smaller winner set
has more losers. A newly promoted label that was also a loser in
the exact process had no more cheaper competitors there, so is
promoted there too. Meld preserves inclusion. The shortfall grows
by at most three per gate, by the size formulas (s−p)₊ and
min(n,s+q), and adds at melds. Thus the rounded rank is at least
r−3L. This argument allows every individual label to change sides
many times.

## 4. A recursive comparison algorithm

Group consecutive fours in each padded class. Use the first
(cheapest) member as representative. It is real even in a padded
group. Order groups by their representatives, keeping each group
contiguous in its internal order. On this artificial order the
rounded expression always moves entire groups. Divide all rounded
move counts by four, convert demotions back to caps using the
resulting bag sizes and solve recursively on representatives.

Every winning representative is an exact padded winner in the
artificial order by inclusion. Every originally cheaper label
belongs to a group whose representative is cheaper, hence is still
before this representative. Diminishing returns implies it wins in
the original padded order as well. Dummies are last there. Thus
it wins in the compressed expression on the real order, which has
the same answer as the original problem.

Mark each winning representative and up to three real predecessors
in its own fresh class. All win because the class consists of clones
in the compressed matroid. These windows are disjoint, losing at
most three marks per class at its beginning. If s is the sample
size and m the number marked, then

    4s ≤ n+3F,         m ≥ r−3L−3F.

Contract all marks in the **original oriented matroid**. Solve this
minor recursively, adjoin the marks and undo any dualisation. The
two recursive calls together have size

    s + n−m ≤ 3n/4 + (3·6 + 15·14/4)n/1024 < 5n/6.

Thus both calls shrink and induction proves correctness. Local work
takes at most 11n comparisons by mergesort on the disjoint lists,
including the base case. The geometric sum gives at most **66n**
comparisons. Neither the artificial grouped order nor the order of
representatives needs to be learned.

## 5. Staying in the class

Duality swaps a cap k on an input of rank r with promotion
max(0,r−k) on the dual. A promotion q on N labels becomes a cap
max(0,N−r−q) on the dual. It commutes with direct sum.
Deletion commutes with both gate rank formulas. Contract a set C
by pushing it to the leaves. At a cap replace k by max(0,k−r(C)).
At a promotion replace q by max(0,q−(|C|−r(C))). In each case
r(C) uses the input to that gate. Substitution into the rank formula
proves these rules, including dependent contractions. A set at a
meld splits by ground sets. Thus all recursive inputs are ordinary
expressions in the same class. Even without a presentation an
expression can be found by unweighted search on the finite rank
tables, closing under the operations to a fixed point.

## Checks and scope

[Lean path lemmas](../../LinearMatroid/TwoHeapPath.lean) check the form
updates, interpolation, nested increments, compressed formula and
legality. [Lean rounding lemmas](../../LinearMatroid/TwoHeapRound.lean)
check the two inclusion steps, size loss, representative implication,
window count and shrink arithmetic. These are parts of the proof.
The complete expression compiler and recursive solver have not been
verified end to end in Lean.

[Path tests](../../scripts/check_two_heap_path.py) include artificial prefix
counts, clipped requests and representative certificates.

## Executable example

[The Python solver](../../scripts/two_heaps.py) uses a strict comparison callback.
For example give labels 0 through 3 costs 8,2,5,1.

```python
from two_heaps import W, D, meld, cap, promote, Solver
left = cap(meld(W(0), W(1)), 1)
right = meld(D(2), W(3))
tree = cap(promote(meld(left, right), 1), 2)
cost = [8, 2, 5, 1]
solver = Solver(lambda x, y: cost[x] < cost[y])
assert solver.solve(tree) == {1, 3}
```

Run `python3 -B scripts/check_two_heaps.py` to exercise ranks, contractions,
duality and recursive solves. The prototype uses recursive Python
tree traversals, so very deep expressions can hit the interpreter's
recursion limit. It deliberately simulates dummies and sorts by
already known integer positions inside a path. These operations
need no extra weight comparisons.

## Arbitrary leaf solvers

Replace the singletons at the bottom by **any disjoint collection
of matroids**. Solve each once on its own labels. Supply its winning
labels as coloops and the others as loops in the upper expression.
This preserves every cheap prefix rank at that leaf, hence also at
every ancestor, even through repeated transfers. The new expression
is in G. Its recursive minors are taken only after this substitution.
The original leaf solvers need never see a minor. Thus the total
comparison cost is at most the sum of the leaf costs plus 66n.

In particular one can mix graphic, cographic, laminar and two-sided
quota leaves and perform arbitrarily many truncations, dual truncations
and direct sums above them. This uses the [MST comparison theorem
referenced here](../graphic/MST_RUNS.md) for graphic leaves and [interval
selection](TWO_SIDED.md) for quota leaves.
