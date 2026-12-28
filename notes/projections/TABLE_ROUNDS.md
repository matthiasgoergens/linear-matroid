# Finding the splitting columns by nominating disagreements

Use the [row refinement problem](ROW_SPLIT.md) on r rows and m
priority columns. **For a table of Littlestone dimension D the union
can be computed in expected O((r+m)(1+D)) comparisons** on every
order. In particular the two-row projection union has an expected
linear algorithm whenever the reduction produces bounded dimension.

[Mixing in a background tree](MIXED_TABLE.md) also permits arbitrary
additional columns of low linear rank.

## The structural parameter

A nonempty group of rows has depth at least zero. It has depth at
least d+1 if some column has two distinct symbol classes each of
depth at least d. Depth is monotone under adding rows. Use the
largest attainable depth as D. This is the binary branching version
of Littlestone dimension, allowing arbitrary symbols. It is at most
floor(log₂ r) since each increase doubles the required number of
rows. All depth computations are unweighted.

For every column independently choose a default symbol of maximum
class depth in the current group. If the group has depth d, every
nondefault class has depth strictly below d. This is the key reason
to use a synthetic row of defaults. It need not occur in the table.

## One round

Start with all rows in one group. In each current group each row
nominates its cheapest disagreement with the group's default row,
or infinity if none. Record the actual symbol there for a finite
nomination. These sets are fixed before the round's comparisons.
One shared [set minima call](../../THEORY.md#verification-and-sampling)
for at most r sets over the same m columns takes expected O(r+m)
comparisons. Groups are disjoint in rows even if all use every
column.

* Report each finite nomination that has a strictly later nomination
  in its group, counting infinity as later.
* Also report a finite nomination with two different nominated
  symbols in the group.
* Group rows by identical finite nomination **and** symbol within
  their current group. Recurse on these groups simultaneously.

These first two rules need just a maximum scan per group. In
particular, if all nominations are finite, the very last nomination
may have to be omitted. On a singleton-indicator table the algorithm
retains everything except the maximum, without learning the order
of all earlier indicators.

For two rows with different nominations the first difference is
the earlier one. For a common finite nomination with different
symbols it is that column. Identical infinite nominations imply
identical rows. Only a common finite nomination with the same
symbol leaves a pair to process, and no earlier column separates
such a pair. These cases prove exactness. Every new group lies in
a nondefault class and drops in depth. Depth-zero groups are already
constant. Thus at most D rounds are needed.

## Examples

* If every column has a symbol with at most k exceptions, depth is
  at most 1 + floor(log₂ k) for k ≥ 1. In any two branches at least
  one has at most k rows.
* If there is one reference symbol per column such that each row
  differs from the reference at most k times, depth is at most k.
  At each split descend through a nonreference branch. No column
  repeats along that path. A surviving row disagrees on the whole
  path. This allows many large overlapping column supports.
* In a binary representation [I | A] with at most k ones per row,
  use A with one zero row. This meets the second condition. With
  at most k ones per column the first condition applies instead.

These conclusions concern the union. Computing all pairwise answers
can still require sorting, already at depth one.

[TableRounds.lean](../../LinearMatroid/TableRounds.lean) proves the
default choice, strict progress and exact decomposition of all
first differences. [The prototype](../../scripts/row_split.py) accepts a batch
minimum oracle and a maximum oracle. The checker implements them by
scans against a known order and compares with direct refinement on
3,000 generated tables, including empty cases.
