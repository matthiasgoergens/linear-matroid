# Delay the rows that make external competitors expensive

[Fresh training](FRESH_BLOCKS.md) gives expected linear comparisons under the range hypothesis alone.

The [regional guard](GUARD_HORIZON.md) can fail because a single
row makes many competitors look nonlocal. There is another option.
Leave that row forced until a larger block needs it. **Each delayed
row costs at most one internal certificate, regardless of how many
blocks or challengers mention it.** The primal and dual can delay
different rows. No repair of an incorrect decision is necessary.

Here is an algorithm using [priced comparison covers](../certificates/PRICED_WITNESS.md).
It applies to arbitrary matroids given a hierarchy. It uses no
competitor thinning and never pays for a separate light list per
block. The condition on its projected exchange graphs is open in
general.

## Setup and result

Use the [shared anchor](SHARED_ANCHOR.md) hypothesis and notation.
There are n labels with reference basis B. Nested partitions have
blocks of size at most 16^i at level i, ending with one block.
The range of the lifted winner count over all reference releases
is at most C n / 4^i for every union of level-i blocks.
Write H(s) = 1 + log* max(2,s), L(s) = H(s) log₂²(2H(s)), and
R(s) = (1 + log₂ log₂(2+s)) L(s).

For a reference release on m labels use the same offset t
(first 4^t ≥ n/m, capped at the root) and marks with rates
δ/2^j at levels t+j, δ = 1/4096. Use both training answers.
Let h = ceil(log₂ L(m)), capped at the last available j.
The graph test below only uses partitions up to this horizon.

* With no further hypothesis the full problem costs expected
  O(n (1 + log* L(n))) comparisons.
* The bound is **linear** if the sum of the maximum matching
  prices defined below has expectation O(m) in every such
  release, over its marks. The maximum is taken separately in
  each direction. A more general sufficient budget is
  O(√(nm)/(1+t)²). There is no requirement on unrelated minors.

The first result concerns all hierarchies satisfying the range
bound. For layouts with small final deficit area a different
[layout algorithm](LAYOUT_SLACK.md) already gives a smaller
iterated factor. The second result gives a route to removing
the factor using the locations of improving exchanges.

## After training

Work in one polarity. Contract F(S), the training winners. The
remaining rows D form a basis. Denote all other remaining labels
by Y. In particular a losing training row is now a challenger.
For block U and delayed row set Z let

    Q(U,Z) = free winners releasing (D ∩ U) − Z against all Y.

All other D rows are forced, so |Q| = |(D ∩ U) − Z|.
This is exactly the new part of the original training query with
those rows added. By greedy persistence the answer is contained
in the global optimum in this polarity. In particular **any**
independently certified global loser can be omitted from Y in
every query. We may first compute all undelayed singleton additions
in both directions by [rank dispatch](../batches/LOCAL_CORE_BILL.md) at
total cost O(m), and remove all opposite certificates from the
challenger graphs. Do not delete reference rows from D.

For U contained in V and Z containing W,

    Q(U,Z) ⊆ Q(V,W),     Q(U,Z) ⊆ Q(U,∅).

Each follows by shrinking the forced predecessor sets. The second
inclusion loses exactly |Z ∩ U| winners for Z ⊆ D. Thus the same
bound holds for the loss of **internal** winners. Sum over disjoint
blocks. In particular if aⱼ is the number of global winners outside
the training answer not certified internally at undelayed level j,
the delayed count is at most aⱼ + |Z|. The shared anchor proof gives

    E(aⱼ + aⱼ*) ≤ 2 C m / (δ 2^j).

These statements allow Z to depend arbitrarily on the order,
training, and earlier answers. There is no conditioning on the
event of selecting a particularly good level.

## One batch at a checkpoint

At level j form the bipartite graph on D and Y joining exchangeable
b,y in different blocks when y is cheaper. Exclude already certified
losers from Y as above. Suppose (Z,K) covers every such edge, with
rows Z and challengers K. Then

    Q(U,Z) − U ⊆ K.

Indeed an external challenger outside K is spanned by forced or
cheaper rows, since every exchangeable row inside U that it beats
is delayed. This argument still uses D even when some of its rows
are already known global losers.

Use a sequence of checkpoints with decreasing delayed sets.
Compute all Q at each checkpoint in one batch per polarity.
Keep internal winners as certificates. In each request contract
the previous internal winners in the current block, in addition
to the prescribed forced rows. Omit certified losers among the
free labels. Never charge a forced row as a candidate. Offer just
the remaining internal candidates and the external list K with
the above exclusions. These operations preserve the exact answer
by the two inclusions and the cover argument. Fundamental supports
were tested **before** these temporary contractions.

Let u be the previous sum of undelayed missing counts in both
polarities plus both previous delay sizes. The total remaining
ranks across both batches are at most u. In one direction they
sum to at most |D| minus all previous internal certificates.
Likewise at most u distinct internal candidates are needed, since
training and both sets of previous certificates settle all other
labels. Thus the expected comparison bill is

    O(|K| + |K*| + u R(16^(t+j))).                        (1)

Use u=m at the first checkpoint. Distinct external keys cost once,
even if offered in every block. At the last checkpoint h take no
delays and offer all challengers, paying an extra O(m) once.
Solve the residual ordinary minor by [FLOOD](../general/FLOOD.md) in expected
O(m) since the undelayed missing count has mean O(m/2^h), or
vanishes at the root.

## Paying for all checkpoints with one matching

Take checkpoints 0, 2, 4, 16, 256, ... (successive squaring
after 2), truncating at h and appending h if necessary. Let

    p(j) = log₂(j) L(j)    for j ≥ 2,      p(0) = 1.

Round up L to an integer for implementation. These prices at least
double along the nonterminal checkpoints. If k immediately follows
j, then

    R(16^(t+k)) = O((1+t)² p(j)).

Indeed k ≤ max(2,j²), the double logarithm contributes at most
O(1+t+log₂(2+j)), and L on a fixed polynomial or one exponential
of j grows by a constant factor. For the t part use
L(16^(2t)) = O(1+t), separating t ≥ k from t < k.

Price each possible exchange by the largest p(j) at a **nonterminal**
checkpoint where its endpoints are separated. Use zero if none.
Only improving exchanges contribute to the maximum matching price M.
For example an edge first united at level t+s has price at most
O(log₂(2+s) L(2+s)), even if it crosses every earlier partition.
Apply the priced witness theorem once per polarity. It returns
nonnegative vertex charges covering the active edge prices in
expected O(m) comparisons, with expected total O(M).

At checkpoint j delay every row of charge at least p(j)/2 and
list every challenger with the same property. These are covers,
and delays only shrink. The sum of p(j) over checkpoints selecting
a particular vertex is at most four times its charge. Thus all
key lists and all terms for previous delays in (1) cost expected
O((1+t)² E(M+M*)). The charges need only cover the edges.
No matching or actual first obstruction is requested.

The remaining terms in (1) cost O((1+t)² m) in expectation
because Σ p(j)/2^j converges. This proves the second assertion
after the [training recursion](SHARED_ANCHOR.md#removing-the-training-oracle).
In detail the nonrecursive bill is O(√(nm)), since
(1+t)² m = O(√(nm)). The sum of child square-root potentials
contracts by a factor at most 1/√2 in expectation.

## Skipping further without a matching estimate

Use no delays and offer all challengers at every checkpoint.
Start at zero, visit 16 and then replace j by 2^j until reaching
h, always clipping the next checkpoint to h. This costs O(m)
per checkpoint for key lists. In (1) the rank multiplier at the
next checkpoint is O((1+t)² (1+j)²) since the double logarithm
of 16^(2^j) is O(1+j) and L(16^(2^j)) = O(1+j).
The rank bills therefore still sum to O((1+t)² m) in expectation.
There are O(1+log* L(m)) checkpoints. Apply the same training
recursion with the common extra factor 1+log* L(n).

## Scope

The price condition can fail when many potential exchanges are
masked by cheap competitors. Conversely one high-degree row in
a region contributes at most one edge to the matching, regardless
of how many protection tests it spoils. For example if all remaining
crossing edges through the horizon touch one row per region of
size Θ(16^h), their total price is O(m). This example assumes
there are O(m/16^h) such regions. No claim is made that small
original ranges force small projected matchings.

[Lean](../../LinearMatroid/RowDelay.lean) checks delayed persistence,
the fundamental-support cover implication, the certificate loss
given the rank difference, and the charge schedule. The full
algorithm and complexity proof are written arguments. The
[reference test](../../scripts/check_row_delay.py) compares reduced and exact
queries in both directions, with independent delay times, on
binary and Vámos instances. It enumerates the relevant active
edges directly in place of the comparison-efficient cover solver.

## The replicated binary obstruction passes this test

Consider the [nearby-row example](GUARD_HORIZON.md#moving-the-row-closer)
with g direct summands of size Θ(s), s = 16^h₀ where h₀ is
the top-level horizon. Padding loops do nothing. The following
argument holds for **every reference release and every anchor**.
The matching test uses the singleton exclusions above.

In a summand, recall the rows bᵢ,rᵢ,d, the challengers
zᵢ = bᵢ + rᵢ + d, and copies x with support consisting of b rows.
The price groups in order are z,b,x,r,d. Every x loses whenever
offered in a reference release. Its b rows are forced or cheaper.

Lift either training answer to a primal basis, undoing the initial
reference release by putting back its forced rows. For primal training
adjoin D before lifting. For dual training first adjoin the remaining
dual rows, then complement on the release. In either case the result
is a reference-release optimum with the appropriate forced labels,
so it contains no x. Each projected exchange in the two algorithms
is an exchange at its own lifted basis, with directions reversed
in the dual. This follows by putting the fixed elements back in
both bases of the exchange.

* In the primal projection all remaining x are excluded. In the
  dual singleton query releasing the row x, it wins because the
  corresponding primal release rejects x. If already in the dual
  training answer it is certified directly.
* In the dual projection an x can only be a row. Releasing just
  that row against all challengers still takes x, as just seen.
  Hence it has no improving exchange.

There is a common constant bound on the size of a crossing cover
for **any** basis omitting x within a summand. Project away d.
At least two basis columns from each triple are needed to span
its two private coordinates. The remaining one place takes d or
finishes exactly one triple. Cover d and that exceptional triple
if present. All other triples supply two basis columns. Their
third column is spanned by those two and the cover, since the
exceptional triple itself spans d. Fundamental supports are unique
in a basis. Thus every exchange between different triples touches
the cover. The two lifted bases may have different covers.

From original level one onwards triples are intact. Therefore at
most 4g edges in a matching per direction can earn more than a
constant price, and the total matching price in both directions is

    O(m + min(m,g) log₂(2+h₀) L(2+h₀)).

To check the recursive budget put x = n/m ≥ 1. We have
(1+t)² = O((1+log₂ x)²) = O(x^(1/4)) and g = O(n/s).
Use min(m,g) ≤ m^(3/4) g^(1/4) and
log₂(2+h₀) L(2+h₀) = O(s^(1/4)). This gives
O(√(nm)) after multiplication by (1+t)², as required.
Hence the new algorithm takes expected linear comparisons on
this family. The point is to separate the two algorithmic tests.
The copies could also be discarded directly on this example.

[Graph checks](../../scripts/check_delay_star.py) inspect both projections over
every release and anchor of a one-cell summand and sampled releases
and anchors of nine-cell summands.

[Arbitrary temporary contractions](../boundaries/SPAN_DELAY.md) replace delayed
rows by a rank cost, allow new choices at each checkpoint, and
give a strict improvement of the support graph test on a fixed
projection.
