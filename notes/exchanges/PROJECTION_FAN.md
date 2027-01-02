# Testing all single extensions of a projection

[Caching projection forests](PROJECTION_CACHE.md) charges certified changes only once when H has maximum degree two.

A [projection](PROJECTION_ROUTES.md) can miss both ends of a short
path. Once we know its answer, try adding **every** remaining column
separately. Many tests can displace the same row. How many different
rows must they find?

## One step

Minimise in a strict order. With reference basis B and optimum G write
X = B−G, Y = G−B, k = |X| = |Y|. Let H be the bipartite graph on X,Y
of feasible single exchanges at B with column cheaper than row. Use

    E_X = Σ over x in X of max(0, deg_H(x)−2)

and define E_Y dually. Neither graph nor answers are available to
the algorithm.

Given certified C ⊆ Y, compute the optimum on B ∪ C. It is B−P+C,
where P ⊆ X and |P| = |C|, since winners persist on restriction and
losers on extension. For every outsider y outside C ask for the
dearest label on its fundamental circuit at this new basis. All these
questions together cost expected O(n) comparisons by
[shared extrema](../../THEORY.md#verification-and-sampling).

A return of y certifies a common column. A different return must
be an original row, since it loses globally and all C win. Collect
the distinct such rows as S. By greedy insertion this is precisely
the extra dropped row for each successful extension by one column.
Every member of Y−C gives such a return. Consequently P ∪ S is a
certified subset of X and

    k − |C| ≤ 2|S| + E_X.                                      (1)

When the receiving rows have degree at most two, **one step at
least halves the number still missing on the opposite shore**.
After the projection solve, only one batch is needed. There is
no requirement on the degrees of columns in this step or on the
number of common labels touching any change.

## Proof by counting the changed partners together

Choose any improving matching M from C onto P at B. For each
y in Y−C choose another such matching from C+y onto P plus the row
returned for y. They exist by [feasible inversion matching](EXCHANGE_PACKING.md#a-feasible-inversion-matching)
at B in the corresponding restrictions. These matchings are for
analysis only. They need not agree anywhere.

Let D consist of the old columns that change partners in at least
one of the new matchings. All their old partners are in M(D).
Every new edge of a rematched column, and every edge assigned to
a fresh y, ends in M(D) ∪ S. Indeed a row of P outside M(D) is
permanently occupied by its old column.

Count distinct edges into M(D) ∪ S. We have at least two per column
of D and one per fresh column. Counting from the other side gives

    2|D| + k − |C| ≤ 2(|D| + |S|) + E_X.

Cancellation proves (1). We could use only the excess at M(D) ∪ S
in the graph restricted to columns D ∪ (Y−C). In particular long
chains of partner changes cost nothing if there is no branching.

## Iteration with exceptions

Keep the **original** reference throughout. Start with C empty.
After each step reverse the dual orientation, using P ∪ S as the
next certified input. Previously certified labels on that shore can
also be included. If mᵢ is the deficit k minus the current input
size, and E = max(E_X,E_Y), then

    2mᵢ₊₁ ≤ mᵢ + E,       mₜ ≤ E + k/2^t.

This statement uses only the initial hidden graph. In particular we
need no assertion that pivoting preserves any degree or sparsity
condition. Both matchings restrict to each connected component of H.
So the same estimate holds **per component**, with local parameters.
A nonempty local deficit also drops by at least one, since at least
one fresh true column in that component has a return there.

Here is an unconditional comparison bound. Set

    H₀ = 1 + log* n,   L = ⌈H₀ log₂(2H₀)⌉,   A = L(1 + ⌈log₂ L⌉).

Let b count vertices of H of degree at least three. On each pass
compute the exact projection using the [two-contact prediction](PROJECTION_ROUTES.md#making-both-projections-inexpensive)
followed by [repair](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
with the [general solver](../general/FUTURE_TREES.md). The projection
alone has at most 2b prediction errors: contracting the marked rows
can lose only marked members of P and introduce at most as many new
drops. Repair on B ∪ C before asking the single extensions. Thus a
pass costs expected O(n + b A). No guessed answer is used as a
certificate.

After t passes solve one more exact projection for the current input.
Its lifted basis differs from G in exactly 2mₜ bits. Repair it on
the original ground set. For any fixed pass count this gives expected

    O((t+1)(n+b A) + A Σⱼ min((kⱼ−t)₊, Eⱼ + kⱼ/2^t)),

where j ranges over components, kⱼ counts changes per shore and Eⱼ
is the larger local excess. A perfect improving matching guarantees
equal shore sizes. Use t = ⌈log₂ A⌉ to get the simpler

    O((n+b A) log₂(2A) + A Σⱼ min(kⱼ,Eⱼ)).

In particular total excess O(n/A) suffices for expected
O(n log₂(2+log* n)) comparisons. This tolerates unbounded branching,
dense inactive edges and unrestricted common vertices. One can
interleave with the general algorithm. The bound still pays for
rescanning common labels. Removing this cost is the obstacle to
a linear bound by this argument.

## Tight even on a subcubic binary graph

Take m ≥ 2. Make a path on m+1 row coordinates, rooted at an
interior vertex s. Name the other vertices a₁ through aₘ. Add m−1
more row coordinates b₁ through bₘ₋₁. With the identity as B use
these binary columns:

* C has the m ordinary path edges (the sum of the two endpoint units).
* For i < m take yᵢ = aᵢ + bᵢ in unit-vector notation. Take yₘ = aₘ.

All columns are cheaper than all rows. Among rows the b's come first,
then s, then the a's. The path edges span the even-parity space on
the path, so modulo C the fresh columns are s+bᵢ and s. They form
a basis of the quotient. Thus every column wins and every row loses.

With C alone the dropped rows are exactly the a's. In the quotient
each single fresh column displaces s, even though its original
support avoids s. So |S| = 1. The two path ends have degree two,
s has degree two and the other m−2 path vertices have degree three.
The b's have degree one. Hence E_X = m−2 and (1) is equality.
Even this first projection has at most two contacts in C per row.
The obstruction is to the progress of this batch, not to linear
optimisation on these graphic instances.

[ProjectionFan.lean](../../LinearMatroid/ProjectionFan.lean) checks
the unchanged-partner exclusion, the edge count from its witnesses
and geometric decay. Existence of the matchings, implementation of
the projection steps and the comparison bound are written proofs.
