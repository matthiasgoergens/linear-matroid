# Searching for a prediction and a reserve together

The [rank test](RANK_BATCH.md) allows us to set aside a low-rank set
of labels R and then change the spanning sets used to defend a
prediction W. Testing one proposed R still leaves a search problem.
Here is a comparison algorithm competing with **all** W and R whose
remaining obligations have a short price description.

The prices are on paths of length two. If y is supposed to beat z,
we only try to show that each known strict predecessor of y beats z.
We can leave the comparison between y and z completely open.

## A quantitative result

Use distinct cheap-first positions w from 1 to n, a transitive order P
already learned, and the true greedy basis G. Let D be the maximum
gain of an [independent advance batch](BATCH_GRAPH.md) under P.
Fix a public nonempty family of rank-sized predictions W, possibly
all such sets. Independence is optional.

For a prediction W and reserve R take a basis T of M/R contained in
W outside R. For every z outside W and R let Y(z) be its fundamental
partners in T, empty for a contracted loop. Form a bipartite graph

    x → z    if x outside R and x P y for some y in Y(z).

Use separate left and right copies, even for the same physical label.
Keep either the full graph or just the arcs not already in P.
Require every retained arc to satisfy w(x) < w(z). In particular a
self-edge disqualifies this witness. Count the reciprocal pairs h,
where x is the latest neighbour of z and z the earliest neighbour
of x. Ignore isolated vertices.

**Theorem.** Fix C and ε > 0. In O_{C,ε}(n) deterministic additional
comparisons we can return a prediction B from the family satisfying

    |G − B| ≤ D + εn + min r(R),                                (1)

where the minimum ranges over all witnesses above with
h log₂(n+1) ≤ Cn. All unweighted work is free. Reserving everything
is always an option. No witness, rank bound or hidden order is input.

For a singleton family the algorithm also gives a certified reserve
of rank at most the minimum plus εn. More generally the **same**
transcript gives this guarantee for every W simultaneously. One can
choose the family after probing by including all W to begin with.

## Why one extra basis suffices

Without the bound on h, the graph test is exactly the reserve test.
In one direction every Y(z) spans z in the contraction. In the other,
give each y in W outside R the clock of its latest strict P-predecessor
outside R, default zero. The test says the clock prefix strictly before
w(z) spans z in the contraction. In particular W outside R spans M/R.
Take T by greedy on these clocks with arbitrary tie breaks. Each strict
prefix of T spans the corresponding prefix of W outside R. Hence Y(z)
is inside that prefix, by uniqueness of the fundamental circuit.
This works simultaneously for every z.

Thus the unpriced optimum for fixed W lies between |G − W| − D and
|G − W|. Compressibility is the additional issue.

## How to search

Enumerate W, R, T and the graph choice using at most 3n+1 bits.
Use the [reciprocal price code](../prices/RECIPROCAL_PRICES.md)
on the two copies. For clarity, specify the multiplicities of the
latest-neighbour map f on the right and earliest-neighbour map g
on the left. Unary counts and separators cost O(n) bits. The counts
determine the maps, since any different assignment on the same
neighbourhoods strictly worsens the sum of the positions but the
counts fix that sum. Reject ambiguous encodings.

Iterate g after f from z to a fixed point i. Each change decreases
the right position and weakly increases the left position. Send
the position of f(i) for each fixed point, using O(n) more bits by
the budget on h. Assign this number to L(z), and take U(x) to be
the smallest L among neighbours of x. For isolated roles use L=0
or U=n. Thus every required arc has

    w(x) ≤ U(x) ≤ L(z) < w(z).

The two roles can need different numbers at the very same label.
Run [price search](../prices/PRICE_CHAIN.md#1-insert-only-at-forecast-slots)
on 2n copies, left immediately before right for each label. Their
positions are 2w−1 and 2w respectively. Give left copies price 2U
and right copies price 2L. Every required arc still has the price
inequality. Comparing copies takes at most one physical comparison,
and comparisons within a label are free.

Use just the edge guarantee of the search. It depends only on the
price inequality, so the graph need not be an exchange graph.
For every true record, outside at most εn exceptional copies, each
required left endpoint is at or before the last retained chain
element through its price, and the right endpoint at or after the
first one beyond its price. This certifies every required arc between
surviving endpoints. The guarantee holds simultaneously, with
different exceptions allowed per record. Project exceptions back
to physical labels. A certified strict comparison between copies of
distinct labels holds in every physical completion, since that
completion gives a consistent order of the copies.

Now enumerate W and reserves again. Test span as in the rank test,
keeping P for the prerequisites but using the **new** transcript
to certify x before z. Return a feasible pair of minimum reserve
rank. Indeed enlarge any witness R by its exceptional labels.
Every old generator is now either reserved or still usable, since
fewer predecessors require testing. The rank increases by at most
the number of exceptions. This proves (1) by the rank test with the
original P. No ranks of weight labels are observed by the algorithm.

## What would settle the comparison question?

On every required minor, a linear-cost preparation giving

    E[D + min r(R)] ≤ c n,      c < 5/64,

for a fixed C would suffice. Take ε smaller than the slack and use
[repair](../repair/THINNED_SQUARE.md). Conversely, an exact solver
itself gives such a preparation. Every extension of its transcript
has the same answer, so D is zero. Every true fundamental exchange
is certified, since otherwise some extension reverses it. By
transitivity the residual two-step graph is empty with W=T=G and
R empty. This converse supplies no way to construct the preparation.

One useful diagnostic for the **full** graph is that a reciprocal
pair through y must use the latest unreserved predecessor of y and
the earliest outsider supported by y as a fundamental partner.
Indeed every combination of those neighbours is present. Thus no
two reciprocal pairs use the same middle. The same argument works
for a whole rectangle of arcs. Deleting already known arcs can
destroy rectangles, which is why we allow either graph.

[Lean](../../LinearMatroid/ReservePrices.lean) checks enlargement,
the rank charge and the batch bound from price inequalities.
The code length, comparison search and choice of T above are written
proofs. The [row probe](../../LinearMatroid/ChainProbe.lean) and
[price lemmas](../../LinearMatroid/PriceChain.lean) cover parts of
the search separately.
