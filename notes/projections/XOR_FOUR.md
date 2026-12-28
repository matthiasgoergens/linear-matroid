# Four released rows in binary matroids

[Counting repeated dates](SPLIT_DEFICIT.md) also bounds the number of
missed winners at every weight cut in arbitrary matroids.

A binary table can split a million rows into two large classes in
one column without needing any further work at that column. Only
**two or more distinct classes splitting at the same column** can
lead to a new four-row certificate. At such a column there are two
ways to pay. One can omit the largest child, or share the work
across all pairs of simultaneous splits.

Fix a binary matroid with reference basis B, outside candidates T and
a hidden strict cheap-first order on T. Compute the exact union U₄
of greedy answers on T after contracting B − J for every |J| ≤ 4.
As usual, include the released rows as candidates via outside parallel
copies if desired. In this case every reported label is a global
winner. A binary representation in basis coordinates is free from the
fundamental circuits, even with just an independence oracle.

## The bound

Use the rows of the B by T binary matrix, **including one extra zero
row**, collapsing duplicates. A split at z is a class agreeing before
column z but taking both bits there. Its two children have sizes a,b.
At each date z with at least two splits define

    R_z = sum of ab over its splits
    Q_z = sum over unordered pairs of its splits of the product
          of the three smallest of their four child sizes
    P   = sum over these dates of min(R_z,Q_z).

For n = |B| + |T| + 1 we can find U₄ in expected **O(n + P)**
comparisons, also capped by sorting. We need no advance bound on P.
If there are no simultaneous splits then U₄ = U₂. The number of
rows, depth and balance of the other splits are unrestricted.

A second bound, putting R = Σ R_z and t = |U₂|, is

    O(n log₂(2 + R/n) + t log₂(2 + n log₂(2n)/t)).

Omit the t term at zero. In particular R ≤ n polylog(n) gives
O(n log log n) asymptotically. For either algorithm one can stop
as soon as U₂ is large enough for the desired progress.

## Why simultaneous splits

A label wins in projection J precisely when its column on J lies
outside the span of earlier columns on J. Equivalently a linear
functional on those coordinates vanishes on the earlier columns and
takes value one here. Over the binary field that means it is the
first one in an XOR of rows from J. Thus U₂ consists of all first
differences of pairs in the augmented table. U₄ consists of first
ones of XORs of four rows, allowing zero padding and repetitions.

Take x in U₄ − U₂ and a witnessing quartet. Up to x the parity is
even, excluding x itself. The first column y separating the four
rows must precede x, since otherwise x would be a pair date. At y
they split two against two. Call the pairs a,b and c,d. Their
internal XORs agree at every column before x and disagree at x.
They cannot both be zero up to x exclusive, since then x would
again be a pair date. Therefore both pairs first differ at the same
z strictly between y and x. They lie in **different** prefix classes
at z and take one row from each of the four children.

## Two ways to catch x

Build the [pair tree and lookup structure](TABLE_ROUTE.md) on the
augmented table in expected linear comparisons. Return U₂ and add
the results of the following searches, choosing one method per date.

* **Explicit pairs, price R_z.** Form the vector a XOR b for every
  pair across the children of each split at z. Find all first
  differences in this new table. Our two vectors occur and their
  first difference is x. Every finite result, even from two pairs
  of the same split, is in U₄. All explicit tables can be concatenated
  into one, since extra comparisons between vectors create only
  valid results.
* **Implicit fourth row, price Q_z.** For each pair of splits take
  one row from each of the three smallest children in every possible
  way. Search for the XOR of this triple in the original table,
  returning the first difference with a closest row, if finite.
  On the witnessing triple the omitted row gives first difference x.
  A strictly better match, including equality everywhere, would
  differ from that omitted row first at x, contrary to x outside
  U₂. Again every finite report is valid. Batch all the queries
  together including the final distance reports.

For example, one date with m splits into singletons costs m explicitly
and binomial(m,2) by queries. Two splits with sizes (1,m) and (1,1)
cost m+1 explicitly but just one query. Both patterns can occur at
once. Neither price is always small. Two balanced splits with all
four child sizes m still have explicit price 2m².

## Finding the children without sorting the dates

In the pair tree a path minimum is the first difference. Each binary
split has exactly one tree edge labelled by its date. Indeed the
corresponding prefix class and its two children are connected by
the path property, and the tree joins the two children just once.
Group edges by the identity of their label. Ignore singleton groups.

For the first bound heapify incident edges latest first. From both
ends of every edge at date z in its group enumerate the components
reachable on edges strictly later than z. These are the child lists.
As in [light queries](LIGHT_QUERIES.md#discovering-the-light-rows),
heap traversal can pause after each discovered vertex, with constant
amortised comparisons per vertex plus constant setup per list.

Advance all unfinished lists for this date in rounds until only one
remains. Set aside that largest list, breaking ties arbitrarily.
The sum of the other lengths is at most 2R_z since a+b ≤ 2ab.
It is also at most 3Q_z. Pair the split containing the largest list
with each other split. The three paid lists there include every
non-largest list at least once, and three positive lengths sum to
at most three times their product. The partial traversal of the
largest costs at most one more vertex than the runner-up.

Now Q_z is known since the largest length never enters any product.
R_z is an affine increasing function of that length. Finish its
traversal only until R_z is known or its lower bound reaches Q_z.
Choose explicit pairs if finished at lower cost, otherwise queries.
The extra traversal costs O(1 + min(R_z,Q_z)). This proves the
first bound, including discovery.

For the second bound use only explicit pairs. Follow the [centroid
method](LIGHT_QUERIES.md#discovering-the-light-rows) for the tree.
For each edge find the first centroid in its split using path minima
to centroid ancestors. For descendants of that centroid, distances
equal to z give one child, and distances strictly later than z give
the other. Unlike the capped recovery there, request **all** later
distances for repeated dates. Specifically use [batched spanning](../batches/SPAN_BATCH.md)
with centre z and additive weights counting descendants at each
distance, summed across its splits. Include the public infinity
distance. The total required value is at most 2R by the same a+b
bound. Thus the ancestor work costs the displayed t term and recovery
costs O(n log₂(2+R/n)). The [large-table bound](LIGHT_QUERIES.md#charging-large-tables-logarithmically)
pays the latter amount for the concatenated explicit table too.

## Scope and checks

[Lean](../../LinearMatroid/XorFour.lean) proves the quartet classification
including the three possible pairings, and why a closest match
preserves a new date. The representation and cost arguments are
written proofs. The [regression](../../scripts/check_xor_four.py) compares explicit,
implicit and mixed searches against direct XOR enumeration, using
oracles for the hidden order. This is an instance-sensitive result
for binary representations. The unrestricted [four-row union](PROJECTION_HOLES.md)
and linear comparisons for arbitrary matroids remain open here.
