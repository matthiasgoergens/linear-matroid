# Combining a known hierarchy with default nominations

Partition the columns of the [refinement problem](ROW_SPLIT.md) into
two sets. Suppose we already have a tree giving the first differences
on one set. The other set has [Littlestone dimension](TABLE_ROUNDS.md)
D. We can find the splitting columns of the **combined** table in

    O((1+D)(r+m))

expected additional comparisons. We need no order between the sets.
In particular, an arbitrary low-rank binary part can be mixed with
a bounded-dimension part, including singleton indicators.

## The background tree

The leaves are the r rows. The lowest common ancestor of i and j
is labelled by the first background column separating them, or
infinity if none. Write this label as t(i,j). Branches can be
binarised by repeating a label. For each recursive group, restrict
the tree to its leaves and suppress unary nodes. This retains every
pair label and costs no weight comparisons.

For binary background columns of rank s, find their minimum column
basis and sort just that basis. Every omitted column is the XOR of
cheaper basis columns. If two rows differ there they already differ
on one of those earlier columns. Thus the sorted basis suffices to
build the tree by partition refinement. The same argument works
over any field. By [rank-sensitive sampling](../../THEORY.md#verification-and-sampling)
and sorting this costs expected O(m + s log(s+1)(1 + log(m/s)))
for s positive. In particular s = O(m^(1−ε)) suffices for linear
cost, and a constant background needs no queries. The rank here
is ordinary linear rank of the supplied column vectors.

## One nomination round with the tree

Use defaults only on the other columns. Row i nominates xᵢ with
key (xᵢ, symbol there), or an infinite key as in the original
algorithm. We must keep rows with no finite nomination in the tree.

A pair with **different keys** has first difference

    min(t(i,j), xᵢ, xⱼ).

A pair with the same finite key may still differ later. Recurse
on those groups with their restricted trees. Equal infinite keys
leave only the background. The following two passes report exactly
the union, with harmless repetition across rounds.

1. At every internal node labelled by a finite t, report t if both
   children have some nomination strictly later than t. Compute
   subtree maxima bottom up. This is safe even for identical keys,
   since both rows match their defaults up to t. Equal infinite
   keys are fully dealt with here.
2. For each finite xᵢ report it if some j with a different key has

       min(t(i,j), xⱼ) ≥ xᵢ.

   This includes equal nominations with different symbols. No
   background column coincides with a nomination.

For the second pass each subtree sends up its largest nomination
and the largest with a different key, keeping just the first if
there is no other key. Send messages down too. The message to a
child combines the incoming message from above and the sibling's
upward message capped at the current node label. A cap takes the
minimum of each score and the label, leaving its key unchanged.
Keep the two best distinct keys after combining.

Indeed an upward message represents all rows in its subtree with
their nomination scores. A downward message at a node represents
all outside rows j with score min(t(i,j), xⱼ), the same for any i
inside that node. For a query excluding one key, one of the two
retained scores achieves the best allowed score whenever any
exists. This property survives union and common capping. Thus the
leaf message answers test 2 exactly.

Only constant comparisons are needed per binary tree node. The
groups are disjoint in rows at each round. After D rounds, process
depth-zero groups once using infinite nominations. This accounts
for the extra one in the bound.

## Consequences

* The [direction example](ROW_SPLIT.md#an-obstruction-to-fixed-row-pair-lists)
  with r = 2^k has background rank k and singleton indicators of
  depth one. This gives expected linear comparisons on **every**
  order of that very table. Fixed sparse rows can miss almost all
  the answer and explicit dense pair reports can force sorting.
* For any represented matroid choose O(n) linear functionals and
  tabulate their values on the n labels. Every splitting column
  is a global winner because the difference of two functionals
  vanishes on its cheaper predecessors and not on it. The theorem
  therefore permits quadratically many such pair tests without
  demanding their separate results. Add a zero row to include the
  original functionals. The same certificate argument works on
  abstract matroids whenever each pair's agreement set is a flat.
* For the [two-row reduction](ROW_SPLIT.md), include each basis
  label as a parallel outside copy with the original priority.
  The union now certifies actual global winners. A selected copy
  must raise rank over the contracted basis labels and the earlier
  copies and outsiders, hence over all original cheaper labels.
  This does not guarantee a constant fraction. In the balanced
  uniform matroid with all outsiders cheaper, every pair selects
  just the same first two outsiders.

[TrieMessage.lean](../../LinearMatroid/TrieMessage.lean) checks the two-key
compression and its preservation under merge and capping. The tree
invariants and rank reduction are written proofs. The [prototype](../../scripts/row_split.py)
uses the same solver with an optional tree. Run
`python3 -B scripts/check_row_split.py` for 3,000 mixed tests using a binary
background and a second alphabet of up to five symbols. The checker
builds the sorted background basis by direct Gaussian elimination in
the known test order. It does not implement the sampling bound.
