# Two forests give an additive contribution from every cheap row

Fix a basis B. A column is an outsider, adjacent to each row of B
it can replace **and beat**. A column with at most two neighbours
is free for the [predecessor forest algorithm](../graphic/PREDECESSOR_FOREST.md).
Remove those columns from the graph when computing degrees dᵢ of rows.
For S ⊆ B write H(S) for the columns with at least three neighbours in S.

**Theorem.** For every λ ≥ 0,

    max_S (|S| − λ |H(S)|) ≥ Σᵢ exp(−λ dᵢ/2).                 (1)

This holds for any bipartite graph. At λ = 1 the left side is
the best [majority margin](MAJORITY_CORE.md) obtained by contracting
the other rows and temporarily deleting the remaining expensive
columns H(S). If g rows have degree at most k they contribute at
least g exp(−k/2), even if every other row has enormous degree.
The earlier two-choice estimate was g/(2 · 3^⌊k/2⌋) for its
nomination procedure. That estimate used the full row degrees.

We can obtain the guarantee from just the rows of degree at most k
using expected O(n log₂(2+k)) comparisons. A small surcharge λ>1
gives a better recursion bound below. The last section shows that
exponential loss is unavoidable for this specific margin, even on
binary matroids and allowing either polarity at the displayed basis.

## A clock for each row

Give row i any rate 0 < wᵢ ≤ 1. Independently draw Tᵢ uniform on
[0,1/wᵢ]. Release i at time Tᵢ. At time t a column is expensive
precisely if its third clock has rung. Call that time T for a fixed
column with at least three neighbours.

The key identity is

    2 E[1/T] = Σᵢ E min(wᵢ, 1/Vᵢ) ≤ Σᵢ wᵢ,                  (2)

summing over its neighbours, where Vᵢ is the second time among all
the others. Exactly the first two rows satisfy Tᵢ < Vᵢ, and for each
of them Vᵢ = T. Ties have probability zero. Conditional on all other
times, the expected contribution 1[Tᵢ < Vᵢ]/Vᵢ is min(wᵢ,1/Vᵢ).
This also proves integrability.

Independently inspect the release at a time with density 1/t² for
t ≥ 1. Conditional on the clocks the probability the column is
expensive is min(1,1/T). Thus (2) bounds its unconditional probability
by half its total rate. On the other hand row i is released with
probability

    ∫₁^∞ min(1,wᵢ t) dt/t² = wᵢ (1 + ln(1/wᵢ)).

Subtracting the expected column bill yields

    Σᵢ wᵢ (1 + ln(1/wᵢ) − λ dᵢ/2).

Each term is maximised at wᵢ = exp(−λ dᵢ/2), proving (1).
This argument uses a single common inspection time. Sampling
the rows independently with their final marginal probabilities
would require a different proof. The clocks are only an existence
argument. No real arithmetic or random timing is needed in the
comparison algorithm.

More generally, discard any columns of total degree at most t and
pay λ for each column seeing more than t selected rows, t ≥ 1.
The same argument with the (t+1)st clock gives denominator t
instead of two, since exactly t rows beat the t-th other time.
The two-forest solver uses t = 2.

## Finding a projection

Use [cell spanning](../batches/CELL_SPAN.md) twice. Give active edges a partition
matroid of capacity three per column. Its rank is at most 3n.
A spanning independent set identifies every column of degree at
least three. On just these columns use capacity k+1 per row,
with rank at most (k+1)n. Every row below capacity reveals its
entire neighbourhood there. Let Q be these rows.

Maximise |S|−λ|H(S)| over S ⊆ Q by free search, taking λ rational.
All column counts needed for this are known. Applying (1) just to
Q gives at least

    Σ_{i in Q} exp(−λ dᵢ/2),                                 (3)

since degrees can only drop when recomputing free columns.
Contract B−S and temporarily delete H(S). At the remaining basis S
the improving exchanges are exactly the induced graph. All remaining
active edges can be learned by [graph correction](../batches/BUCKET_GRAPH.md)
in expected linear comparisons. For each column its cheaper
fundamental partners plus at most two further rows span it. Compute
the optimum F by two spanning forests. Restoring H(S) preserves
all rejections outside that set, so F ∪ H(S) contains the true
projected optimum. Its size is |S|+|H(S)| and its rank is |S|.
Everything here works even if none of the rows initially nominated
themselves.

## Pay the recursive cost at the same time

Suppose that in the smaller orientation of rank r, whenever
n < 4(D+2)r, preparation costing expected A n comparisons supplies
a basis with E|Q| ≥ δr for some 0 < δ ≤ 1. Take an integer
D = max(1,k) and λ = 1+1/D. Require the promise throughout the
recursion, with the same k and constants. Then the expected cost of
exact optimisation is

    O((1+A+log₂(2+k)) (1+k) exp(k/2) n / δ).                   (4)

Use potential n + D min(rank,corank). Write s = |S| and h = |H(S)|.
Recursively solve the restriction of the projection to F ∪ H(S).
All its s winners lift globally by diminishing returns. Contract
them in the original problem and recurse. The first child has
corank h and the second rank r−s. The potential drop is at least

    D s − (D+1) h = D (s−λh).

By (3) its expectation is at least D δ r exp(−(k+1)/2), hence at
least δ n exp(−(k+1)/2)/12. The surcharge pays for the extra h
labels, so D need not grow exponentially. For n ≥ 4(D+2)r the
ordinary fair restriction and survivor recursion drops at least
n/4 in expectation, since the children have total expected size
at most n/2+2r and each rank at most r. Telescope as in
[majority recursion](MAJORITY_CORE.md#pay-for-the-corank-of-the-list)
to obtain (4). The hypothesis on the basis is still open in general.

## A binary obstruction in both directions

Start with a perfect binary tree of height h ≥ 1. Each leaf names
two rows, giving r = 2^(h+1) rows. For every internal node except
the root, put two columns adjacent to all rows below it. For any
subtree not containing the root, the number of selected rows minus
the number of expensive columns belonging to nodes of that subtree
is at most two. Induct from a leaf. If at most two rows are selected
the bound is automatic. Otherwise the two children contribute at
most four together and the two columns at the node cost two.
Summing the top halves gives an upper bound of four for the entire
tree. Additional edges or columns can only reduce this maximum.

Here is how to make the example symmetric and invertible over GF(2).
Index the columns by the same leaf pairs as the rows. Assign each
internal node other than the root its own column pair in the
**opposite** half. This fits since each half has one fewer internal
node than leaves. Put ones for the indicated incidences and take
the union with the transpose. The resulting symmetric matrix A
has zero diagonal and is constant on each two-by-two block. Thus
A² = 0 over GF(2), since the contributions of each intermediate
pair cancel. Set T = I+A. It satisfies T² = I and contains every
required incidence.

Use the binary matroid [I | T] and put all T labels before I.
Both sides are bases. At I the active graph is the support of T.
At the complementary reference in the reversed dual it is the
transpose, hence identical. At least half the rows are indexed by
pairs assigned to parents of leaves (for h ≥ 2). Their degrees
are at most 2(h−1)+4+1 = 2h+3, counting ancestors, the transpose
and the diagonal. For h=1 the bound holds directly. Yet (1)'s
left side is at most four in both orientations for λ ≥ 1.
As a fraction of r this is exponentially small in k = 2h+3.

The example limits even exhaustive search over *all* row subsets
for this one reference, without any restriction on projection size.
[Earlier obstructions](PROJECTION_LAYERS.md) concern a different
score involving unions of many small projections. There is no
comparison lower bound here. Taking T as reference solves this
order immediately.

## Checks

[Lean](../../LinearMatroid/ThirdClock.lean) proves the finite-grid charge
for the third largest reciprocal clock, including ties, the
finite summation given tail bounds, the potential arithmetic and
the tree recurrence. With ties the charge is an inequality.
Continuous integration, the algorithm and the matrix construction
are written proofs. [The checker](../../scripts/check_third_clocks.py) tests
771 exact clock integrals, 184,821 small graph representatives,
the tree margins and binary involutions. Run
`python3 -B scripts/check_third_clocks.py`.

For arbitrary weight orders see [what the trees encode](TREE_EMBEDDING.md).
