# Many two-row searches on the same weights

[Colour levels](COLOUR_TOWER.md) use this to search polynomially many
projections in log* n for a logarithmic factor in their number.

We use the [large-table bound](LIGHT_QUERIES.md#charging-large-tables-logarithmically)
from the three-row search, recalled below. Take an arbitrary symbol table with r rows and n ≥ 1 columns in
a hidden strict priority order. Return the labelled tree of
[first differences](TABLE_ROUTE.md). The expected number of
comparisons on every fixed order is

    O(n log₂(2 + r/n)).

Thus for **any batch** of matroids on subsets of n common labels,
with supplied bases of total size r, we can return separately for
each matroid the union of free winners of all its one- and two-row
releases, within this bound. Different matroids can have different
candidate sets. This is a comparison theorem with free structural
work. It does not give the answer for each pair separately.

## A single extra layer

Collapse equal rows for free and put them back by infinite edges.
For at most n distinct rows use the existing linear builder. Otherwise
write r for the remaining row count and take a uniform n-subset.
Build the original structure on that sample, using all n columns.
Apply just [one extension](TABLE_ROUTE.md#adding-one-layer) to it.

The first task is to search the sample for r−n queries. The original
search uses two shared extrema batches per layer of size l on the
stored sample chain, with O(l+r) sets on O(l) labels. These cost

    O(l log₂(2 + r/l))

by [shared extrema](../../THEORY.md#verification-and-sampling). The
stored sizes are at most n/2^j at depth j. The displayed expression
is increasing in l and hence bounded up to constants by

    (n/2^j) (j + log₂(2 + r/n)).

Summing gives the claimed cost. The new departure and grouping
batches have O(r) requests on at most n labels, so fit as well.

For a fixed row give it child size zero if sampled. If its new
child has size at least t, the smallest class of size at least t
on its fixed chain of prefix classes missed the entire sample.
This has probability at most exp(−nt/r). Summing for t ≥ 1 bounds
its expected child size by 1/(exp(n/r)−1) ≤ r/n. Thus

    E Σ_child |child|² ≤ r²/n.

Request all pair answers inside children in one minima batch. In a
child of size l at most l−1 distinct labels occur, since every
first difference splits a class. Compare all pairs of these labels
within each child using **one more shared minima batch** of two-key
sets across the children. Each batch therefore costs in expectation
O(n log₂(2 + (r/n)²)) by concavity, as required. The assembly and
path argument are unchanged. Charging each two-key request
individually here would lose the result.

## Different matroids

Get the singleton answers together in one batched minima call on
r sets. Apply the [row reduction](ROW_SPLIT.md#from-projections-to-one-table)
inside each matroid. Tag a row with its instance and singleton
nominee in a public column preceding all real columns. Pad missing
columns with a constant inside that instance. Rows without a nominee
can be omitted. A path between rows with the same tag cannot have
a tag edge because its bottleneck would be the public column.
Thus the real edges within each tag give all its splitting labels.
Union those within each instance and include the singleton answers.

This dependence on r is sharp up to constants for separate reports,
capped by sorting. For 2 ≤ d ≤ n split keys into blocks of size d,
discarding leftovers. Ask one rank-one uniform question per pair
inside each block. Even singleton answers sort the blocks, using
Θ(nd) total rows and requiring Ω(n log₂ d) expected comparisons
on some order by counting uniform block permutations. For trees
alone use two rows per pair with a private tag and differences
exactly on that pair. This lower bound does not address the union
across all instances.

[Python](../../scripts/table_route.py) implements the extra layer
and tagged batch, using batch extrema oracles. [Tests](../../scripts/check_table_route.py)
compare queries, paths and projection unions against direct scans.
The [existing Lean lemmas](../../LinearMatroid/TableRoute.lean) cover
routing. The sampling and cost estimates above are written proofs.
