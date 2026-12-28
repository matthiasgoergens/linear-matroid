# Exact interval projections can lose to one fallible prediction

[Colouring whole blocks](RANK_COLOURS.md) bounds the formula
by two rank discrepancies and the nullity of the prediction.
This extends to bounded-height laminar approximations.

On a family of binary matroids with n labels and two supplied bases,

* there is an order on which even hindsight choices of t weight
  intervals and safe laminar projections of total support L can
  assign only O(L/log n + t log³ n) distinct labels,
* a single partition matroid predicts the minimum basis with
  O(n/√log n) mistakes on **every** order, so exact optimisation
  costs expected O(n) comparisons,
* every cut with at least c log n labels on each side has
  connectivity at least c log n for some absolute c > 0.

In particular, even n^0.99 intervals do not suffice with linear
support. This refutes the universal applicability of the assignment
criterion in [projection splitting](PROJECTION_SPLIT.md#5-a-hindsight-criterion-using-independent-assignments),
including both polarities. It gives **no lower bound on comparisons**
for general algorithms. The difficult order for projections will
even have an obvious optimal basis.

## How to measure the error of a partition prediction

Partition an arbitrary matroid into blocks. Pick the cheapest qᵢ
labels Aᵢ in each block Eᵢ, leaving Bᵢ. Suppose the quotas sum to
the rank. A miss is a true winner outside the prediction. Fix the
sets Aᵢ and forget all other comparisons.

**The maximum possible number of misses is attained by visiting whole
blocks.** In each block first visit Aᵢ and then Bᵢ. Thus the exact
answer is the maximum over block permutations of

    Σᵢ [ r(Dᵢ ∪ Eᵢ) − r(Dᵢ ∪ Aᵢ) ],

where Dᵢ is the union of earlier blocks. This specialises the
[prerequisite problem](TREE_PEEL.md) and improves the
[random block estimate](BLOCK_ORDER.md) to equality for this local
rule when optimising the permutation. It also holds with fixed
within-block orders if predictions are prefixes.

For the upper bound scan the actual interleaving. Just before the
first Bᵢ label of each block, open the entire block and add its
summand to a budget. Append blocks with empty Bᵢ at the end.
Let S be the real prefix and D the union of opened blocks. Maintain

    misses so far + r(S ∪ D) − r(S) ≤ budget.

Opening a block raises the potential by at most its summand since
Aᵢ is already in S. Processing a prediction cannot increase the
potential by diminishing returns. Processing any other label leaves
S ∪ D unchanged and pays exactly one for each miss. The converse
is the whole-block scan itself.

[BlockPrediction.lean](../../LinearMatroid/BlockPrediction.lean) checks
the invariant and final bound for such events, even with overlapping
prerequisites. The translation from permutations is as above.

For a simple unweighted sufficient test, sum over blocks the local
rank minus the minimum rank of any qᵢ-set in that block. This bounds
the formula by diminishing returns. If the sum is O(n/P), where P
is the double times triple logarithm in [repair](../repair/REPAIR_FRONTIER.md),
linear selection within each block and repair give an exact expected
linear comparison algorithm. The test can also use the exact formula
maximised over all Aᵢ. Finding a good partition is free in this model.

## A chain of binary matrices

For large d divisible by four let m = 65536 d³, p = 2^d and n = 2mp.
Use a single invertible binary m by m matrix F with

1. at most 2d entries equal to one in each row and column,
2. at least da/3 private neighbours for every set of a ≤ d² rows
   or columns (a private neighbour has exactly one edge to the set),
3. rank at least m−s for every m labels in [I | F], with
   s = O(m/√d).

For existence start with the [matching construction](../lower-bounds/MENU_BARRIER.md)
through size m/(65536d) = d², giving da/2 private neighbours.
Use the [sparse noise estimate](SPARSE_NOISE.md) with flip probability
d/(64m) before diagonal completion. With positive probability the
rank bound holds for all diagonal corrections and at most d/8 bits
per line change. Each altered bit in a selected line can destroy
at most one private neighbour. Including completion leaves at least
da/2 − a(d/8+1) ≥ da/3. Reuse this one matrix in every packet.

Represent M by [I | A] with p diagonal blocks F in A. Put a matching
of size d² in each immediately superdiagonal block, and zeros elsewhere.
A is invertible. Packet i consists of the m identity labels for row
group i and the m outside labels for column group i.

Predict the cheapest m in each packet. Each packet restriction has rank
at most m+d², since only d² extra row coordinates occur. Projecting
onto its own rows shows that every m-set has rank at least m−s.
Thus there are at most p(s+d²) misses, hence at most twice that many
bit errors. This proves the algorithmic claim without solving a single
packet exactly. The predictor may be dependent.

## Why intervals fail

Use packet order, rows before columns in each packet. Slice any
contiguous interval by contracting the cheaper prefix and deleting
the dearer suffix. The prefix spans exactly its identity rows, since
each outside label uses only earlier rows. The remaining representation
is obtained by simply retaining the interval's rows and columns.
For the dual in reverse order the same reasoning uses the transpose
with reversed packet indices and the two roles exchanged.

Exclude the first two and last two touched packets from the core X.
Let I be all row labels strictly between the first and last touched
packets. Every core column has its entire remaining neighbourhood
in I. All packets contributing to I are complete.

Take any safe laminar quotient Q of this slice. We claim

    d r_Q(X) ≤ 3 |support Q|.

Drop loops and represent the quotas by a binary tree. Every fundamental
circuit consisting of a column and its incident rows remains cyclic
in Q, since a rank increase in Q would also be one in the slice.
At nodes with quota greater than 2d+1 split into children. The circuit
tests pass to each child since each circuit has size at most 2d+2
and the cap cannot truncate it. Stop at leaves or lower quotas.
See [the tree argument](BRANCH_BARRIER.md).

In a terminal block T let a count its labels from I. Core rank there
is at most a, since each live core column is spanned by its incident
rows within the block. If a > d² use the block cap 2d+1 instead,
which gives d times core rank at most 3|T|.

Otherwise apply private expansion in each complete interior packet
to its rows in T. This gives at least da/3 distinct columns. Each
has a fundamental circuit meeting T at its private row. A singleton
intersection would contradict cyclicity and liveness. Hence either
the column itself or its matched predecessor row belongs to T.
These witnesses are distinct across columns since the cross edges
are matchings. Thus da/3 ≤ |T|. Sum over terminal blocks.

[IntervalBarrier.lean](../../LinearMatroid/IntervalBarrier.lean) proves
this core rank bound from the circuit, enclosure and private witness
hypotheses. It handles the second witness by mapping both the column
and its possible predecessor to the same column.

Assign arbitrary independent sets in the projections, counting each
label once, even allowing overlapping intervals. Core assignments
cost at most 3L/d in total. The remaining assignments cost at most
8mt **once per interval**, regardless of the number of projections.
This proves the stated bound.

For disjoint intervals the alternative average-coverage criterion
also fails with linear total rank R. Contract a uniform prefix of
floor(εN) labels in each N-label slice in the relevant orientation
and restore them as loops. This preserves safe laminar projections.
The [prefix estimate](PROJECTION_SPLIT.md#4-getting-sparse-supports-from-just-the-average-union)
bounds expected remaining support by R/ε. Assign each remaining
winner to one reporting projection. Including both prefixes gives
expected coverage at most 2εn + 3R/(εd) + 8mt. Take ε = 1/√d.

## Connectivity check

For a cut U,V the connectivity r(U)+r(V)−r(E) equals the sum of
the two ranks of A from rows on one side to columns on the other,
by eliminating the identity labels. It dominates the sum of the
packet connectivities by block triangularity, taking nonsingular
minors on each diagonal.

Within one packet let the smaller side have a rows and b columns,
z = a+b ≤ m. Take min(a,d²) of those rows. While u remain and
du/3 > b, some private column is on the other side. Peel its unique
row. These pivots form a triangular minor, giving at least
min(a,d²)−floor(3b/d) rank. Transpose for the other direction.
For z ≤ d/3 both ranks are full since the opposite count is less
than d/3 whenever the shore being peeled is nonempty. For
d/3 < z ≤ d² their sum is at least z(1−3/d) ≥ d/4. Up to d³/6
beyond that, it is at least d²−3z/d ≥ d²/2. For larger z extend
the smaller side to m labels and use property 3 on both sides
to get at least z−2s ≥ d/4 for sufficiently large d.

Thus if global connectivity is below d/4, the sum of packet minority
sizes is below d/4. Adjacent packets cannot have different majorities,
since their crossing matching alone would give rank at least d²−d/4.
All majorities agree, so the minority sizes sum to the entire smaller
side. This proves the cut claim. The construction, connectivity and
asymptotic estimates are written proofs.
