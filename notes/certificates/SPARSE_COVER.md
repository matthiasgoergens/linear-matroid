# One comparison transcript protects every small cover

[Thinning the pilot](THIN_COVER.md) allows another O(n) arbitrary
hidden active edges in the linear case, even a perfect matching.

Fix a public bipartite graph on n labels. A column beats a row
when it is cheaper, breaking ties by ID. Keep only edges where this
happens. We may also include any public edges known to be active.
Let k be the minimum vertex cover size of the **hidden** active edges
alone. Even a dense public part is free.

**Theorem.** For fixed ε > 0, in expected

    O_ε(n + k log₂(2+k))

comparisons we can ensure the following on every run. For **each**
cover D of the active graph there is a superset D' covering all
possibly active edges in the final transcript, with

    |D' − D| ≤ ε |D|.

All extensions can preserve D exactly on the same set S of at most
2k vertices covering the hidden active edges. We return S. Neither
k nor D is needed as input. Unweighted computation can be exponential.

In particular, when k ≤ n/log₂(2n) the comparison cost is linear.
The [pivot descent](PIVOT_DESCENT.md) already gives nearly minimum
cardinality in expected linear comparisons even for large k. The
point here is to preserve **options**, including for objectives
chosen after the comparisons. Any public score increasing by at most
one per added vertex can be minimised over certified covers within
ε|D| of its value at any true cover D. No submodularity is required.

## The probe lemma

Each of m rows has a target and a known ordered list of partners.
A comparison asks whether position j is in an unknown initial segment.
There are L records, forecasting one position per row or a blank.
Include an all-blank record. Take h ≥ 1 with L ≤ 2^h.

For any positive integer a, in O(2^a m + h) deterministic comparisons
we can arrange that **every** record with c confirmed positive
forecasts and d unresolved forecasts satisfies

    a d ≤ 3h + 1 + c.                                        (1)

A comparison inferred by transitivity within the row counts as
confirmed. A blank never counts. A long list with nearly all negative
answers might have very few positive forecasts even across many rows.
This is where the ordinary [row bound](../prices/CHAIN_PROBE.md),
which has m in place of the positive count, can be expensive.

### Scan

Skip the empty input. Put B = 2^a, K = ⌈Bm/h⌉. Give each record
initial weight one. Within a row freeze the starting total W,
including blank records. Sort nonblank forecasts by their known
indices. While pending forecasts have mass at least W/K, compare
at the first index where cumulative pending mass reaches W/K.

* On yes, halve the weights of all pending records through that
  index including ties. Set those forecasts aside and repeat.
* On no, all forecasts at or beyond that index are negative.
  Stop and leave the strictly earlier pending forecasts unresolved.
* If mass runs short, leave all pending forecasts unresolved.

Multiply the weights of unresolved records by B. All other weights
apart from the halvings stay unchanged. Start afresh on the next
row with these updated weights.

### Accounting

With f yes probes in a row, their disjoint blocks have total mass
p ≥ fW/K. The unresolved mass g is at most W/K. Thus the new total Z
satisfies

    2Z + p ≤ 2W + 2Bg,
    2K Z + f W ≤ 2K W + 2B W.

Sum the logarithmic changes as in [rare probes](../batches/RARE_PROBE.md).
For clarity, ln(Z/W) ≤ (2B−f)/(2K). The blank record keeps final
weight at least one, so the total t of yes probes is at most
2K h ln 2 + 2Bm. There is at most one no per row. The final weight
of any particular record is 2^(ad−c), so

    ad − c ≤ h + Bm/(K ln 2) ≤ 3h.

The integer proof allows one extra bit. The halving is important.
It lets a confirmed positive pay both for probing further in this
row and for less precision on this particular record in future rows.

## From arbitrary graphs to ordered lists

Run the [matching pilot](MATCHING_PILOT.md) on the hidden graph.
The endpoints S of its maximal matching cover every hidden active
edge and |S| ≤ 2k. Every completion of the transcript satisfies this
cover property since the matching algorithm is always correct
(fix its coins). Alternatively, verify the remaining rectangle with
one batch of set extrema on its public neighbourhoods. Sort S.
If S is empty we are done.

Use the vertices outside S as targets. For each row target list its
neighbours in S cheapest first. For each column target list its
neighbours in S dearest first. Only hidden proposals need appear.
Each list has the required initial segment of active edges.

Use one record for each mask A ⊆ S. Its forecast is the first list
entry outside A, or blank if none exists. Take h = |S|. For any
true cover D use the record A = D ∩ S. Every confirmed positive
forces its target into D, so c ≤ |D|. Add to D every target with
an unresolved forecast in this record. The resulting set covers
all possible edges. Internal edges of S have known directions,
outside edges are excluded by the pilot, and a negative forecast
rules out all neighbours outside the mask in its list. Public
active edges were already covered.

Since h ≤ 2k ≤ 2|D| and |D| ≥ 1, (1) bounds the additions by
8|D|/a. Take a ≥ 8/ε. The very large constant is a limitation.
The matching pilot and sorting S account for the k log₂(2+k) term.

## Application to exchange graphs

At a reference basis R let D consist of rows A and outsiders H
covering every improving exchange. Allow H to be split into T to
contract and Y to retain. The [outsider objective](../projections/OUTSIDER_SPAN.md)
in twice-rank units is

    |R − A| − 2 rank_{M/A}(T) − |Y|.

For the extended cover contract the extra rows and retain the
extra outsiders. Contraction only decreases the displayed relative
rank. Thus we lose at most ε(|A|+|H|) in the objective, while still
being able to optimise over all choices of T. This also works if
a preliminary pass has already exposed an arbitrary graph of hits.
Only the remaining hidden hits enter the pilot size. In contrast to
[exchange prefixes](../projections/EXCHANGE_SPAN.md), the retained
rows can be scattered arbitrarily without paying for omissions.

This leaves open how to handle a large matching of hidden hits
without sorting its endpoints. For example, a perfect matching of
publicly specified pairs is easy by direct comparison even though
the pilot could include every vertex.

## Checks

[Lean](../../LinearMatroid/SparseCover.lean) proves the block mass
bound, the integer potential calculation for a trace, (1), the
probe budget using a blank record, and the cover extension given
sound reports and precise internal edges. The construction of the
trace from sorted lists, pilot and matroid application are written
arguments. The [executable audit](../../scripts/check_sparse_cover.py)
checks the scan, including ties and all masks on small instances.
