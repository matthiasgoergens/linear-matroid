# Pay for missed winners with disjoint possible exchanges

[Dyadic prices](DYADIC_PRICES.md) give a tight Θ(n log n) bound on the total comparison price needed to pay for every possible loss from one fixed order.

[One matching covers every mistaken label](EXCHANGE_SATURATION.md)
using reversed possible exchanges. Two maxima per outsider bound the
mistakes on a specified subset of the predicted basis.

[Three chains](EXCHANGE_GRID.md) show why common winners matter.
With d missed winners only about 2√d disjoint possible exchanges
may join the two sets of disagreements. This is sharp for the
three-chain construction.

A comparison transcript P leaves a [graph](SWAP_COMPONENTS.md) of
possible exchanges. We can leave some of these comparisons unresolved
and bound the resulting error. This works for **every matroid**.

## An observable upper bound

Guess any extension p of P and compute its greedy basis H. Write q
for the true cheap-first order and G for its greedy basis. Keep only
possible exchanges xy with

    x in H, y outside H, x before y in p, y before x in q.

Call this hidden bipartite graph D. Then

    |G − H| ≤ maximum matching size in D.

In fact there is a matching saturating G − H. Each partner in H can
be a common winner. For example in rank two on three labels, with
orders x w y and y w x, the construction pairs y with w.

We can obtain a certified upper bound within a factor 1+ε of the
matching size in expectation, for fixed ε > 0 in expected O(n)
comparisons. Apply [pivot descent](../certificates/PIVOT_DESCENT.md) to the public
proposals above, omitting the last test. Its returned vertex cover
always suffices and König's theorem gives the approximation. This
approximates the certificate size. The actual error can be smaller.

**Proof.** Take any missed winner y. Start with its strict q prefix
and add labels in p order until y stops raising rank. Such a drop
exists at latest when adding y. Denote the triggering label by x.
Just before it, the set S is the union of the strict p prefix of x
and the strict q prefix of y. The drop means

    r(S+x) + r(S+y) > r(S) + r(S+x+y).

By symmetry x raises rank over S and therefore wins in p. So x differs
from y. Neither is already present, giving both order inequalities.
Both prefixes are ideals of P. Their union is an ideal at which both
labels are available, exactly the witness for a possible exchange.
Finally x cannot be used twice. Starting with its strict p prefix and
scanning in q order, its unique drop occurs at y. This is the last
arrow on each [dot path](INVERSION_MATCH.md). Using just that arrow
preserves the local exchange witness.

One may require the witnessing ideal to contain the entire strict p
prefix of x, a public restriction. Or use any common comparison
relation of the two orders. These edges need not be tested at H.
[Fundamental exchanges](EXCHANGE_PACKING.md) give a different bound.

## Combine rank slack and unresolved comparisons

Choose any list of P-ideals A. Group by membership signature, with
more ones first and then zeros first lexicographically. Let F(G) be
the sum of r(A) − |G ∩ A| over the list. Compute H by greedy in this
cell order with any P-compatible tie order. For analysis let J use the
same cells with true tie order. Both orders extend P, since every
known predecessor belongs to at least the same masks.

[Additive refinement](../cuts/ZERO_FIRST.md) gives |G − J| ≤ F(G). Apply the
matching theorem to H and J. All reversals are inside cells and there
they are reversals against the true order. Thus

    |G − H| ≤ F(G) + ν(D inside cells).

Here D uses the synthetic predicted order and the true order. One can
further shrink the graph by imposing the cell order on P before
computing possible exchanges for the second term. Only the two
synthetic orders have to satisfy those extra constraints.

In particular a star of arbitrarily many unresolved edges costs at
most one miss. In a rank-one component with one guessed minimum and
all other labels cheaper, the star bound is attained.

## A preparation criterion with exceptions

Before choosing masks, give each possible exchange e an arbitrary
guessed direction and each label v a public nonnegative price z(v).
Write U for edges with endpoint price sum below one. Use any finite
family of P-ideals with nonnegative rates c(A). Set

    K(G) = Σ_A c(A) (r(A) − |G ∩ A|),
    d(e) = Σ_{A separating e} c(A),
    W = Σ_{e in U with wrong guess} exp(−d(e)).

For each fixed input there is a prediction with

    expected misses ≤ K(G) + Σ_v z(v),
    expected comparisons O(n log(2 + W/n)).

**Algorithm.** Independently select each mask with probability
min(1,c(A)). Within the resulting cells, learn all directions of U
using [correction by buckets](../batches/BUCKET_GRAPH.md). Choose any within-cell
extension respecting those answers and P. It exists because the true
order restricted to that cell works. The initial guesses can be cyclic.

Each edge stays inside a cell with probability at most exp(−d(e)).
Thus the expected number of wrong proposals sent for correction is
at most W. Condition on the masks and use concavity of the logarithm.
The expected slack is at most K(G). Every remaining matched edge has
price sum at least one, and disjointness pays for all of them. This
also works with no initial guesses by charging every edge in U to W
and simply comparing the surviving pairs directly when W = O(n).

For example, with m possible edges, zero vertex prices and masks
separating each edge to total rate at least one, multiply rates by
log(max(1,m/n)). This leaves at most n expected direct comparisons.
If m ≤ n skip masks entirely. Only possible exchanges need separation,
unlike the [all-incomparable-pairs criterion](../cuts/IDEAL_MATCHING.md).

If on each minor expected linear preparation gives E W = O(n) and
E[K(G) + Σ z] ≤ n/24, [square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
gives exact expected linear comparisons. Expectations may include
preparation randomness. The parameters must be chosen without seeing
the hidden order. One conservative public substitute for each slack
is its maximum over compatible extensions, computable by free search.
Finding suitable preparations in general remains open.

[Lean](../../LinearMatroid/ExchangeCover.lean) proves the legal square,
matching and scaled fractional payment bound for orders agreeing
between cells. [ZeroFirst](../../LinearMatroid/ZeroFirst.lean) proves the
separate additive inequality. Their composition and the randomised
algorithm above are paper proofs. These are comparison bounds only.
