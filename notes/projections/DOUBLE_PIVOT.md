# Two releases per name without knowing the pairs

[One prescribed extension per target](CIRCUIT_SPONSOR.md) permits any fixed number of extra rows and covers short circuits behind a hidden contraction.

[One completion](PIVOT_CUT.md) releases at most one row per sampled
name. We can use the second row allowed by [the sampling theorem](TARGET_SPONSOR.md)
to handle a different kind of uncertainty.

Fix a basis B in the optimisation problem. Sample labels S as before.
For **any** U ⊆ B let d(S,U) be the minimum intersection size of
two bases of the restriction to U after contracting S. Allow the
two bases to coincide. Retain contracted rows as loops.

**Theorem.** There is a price-free rule R with R(∅) empty, monotone
under adding names and growing by at most two rows per name, such that
simultaneously for every U

    |U − R(S)| ≤ d(S,U).

In particular if U contains two disjoint spanning sets in the
contraction, every row of U is released. The ordinary completion
bound charges the size of one basis instead. Neither U nor the two
spanning sets need be given.

All structural ranks below may even come from a separate auxiliary
matroid with B independent. Think of rows and names as separate
labels, using parallel copies where they coincide. Only the final
greedy answers F(U) use the optimisation matroid.

## Constructing the rule

Write ρ for auxiliary rank. On rows define

    N_S(X) = |X| + ρ(S ∪ (B − X)) − ρ(S ∪ B).

This is the dual rank of the row restriction after contracting S.
Take the union of two copies of that matroid, of rank

    q_S(X) = min_{Y ⊆ X} [2 N_S(Y) + |X − Y|].

Equivalently one can use this formula directly. It is zero at the
empty set, monotone with unit increments and submodular by uncrossing
two minimisers. Use the greedy basis R(S) for q_S in any fixed row
order. Since B is independent, q_empty is identically zero.

When S grows to S' by one name, N increases by at most one pointwise,
and the gain is increasing in X. Indeed it is the marginal rank of the
name over S ∪ (B − X) minus its marginal over S ∪ B. Thus for old
capacity f = 2 N_S and new capacity g = 2 N_S',

    g(Y ∩ Z) + f(Y ∪ Z) ≤ f(Y) + g(Z).

Apply this to minimisers for the old rank on X and the new rank on
X'. Their intersection and union are feasible for the new rank on
X ∩ X' and old rank on X ∪ X' respectively. The uncovered cardinalities
also satisfy the inequality, element by element. Taking X a prefix
and X' that prefix plus the next row proves that every old greedy
pick persists. Using the old minimiser for B in the new formula
bounds total growth by two.

## Why the overlap suffices

For T ⊆ U put h(T) = ρ(S ∪ U) − ρ(S ∪ (U − T)). Both spanning sets
need at least h(T) rows in T, so

    2 h(T) − |T| ≤ d(S,U).

In fact the maximum is d by the same two-copy rank formula on the
restriction of the contraction to U. The maximum union of two bases
has size twice the rank minus their minimum overlap.

Let Y minimise the formula for q_S(B) and put T = Y ∩ U. Then

    N_S(Y) − N_S(Y − T)
      = |T| − [ρ(S ∪ (B − Y) ∪ T) − ρ(S ∪ (B − Y))]
      ≥ |T| − h(T),

since U − T ⊆ B − Y. Use Y − T in the formula on B − U. This gives

    |U − R(S)| ≤ |U| + q_S(B − U) − q_S(B)
                ≤ 2 h(T) − |T| ≤ d(S,U).

The first inequality only uses independence of R(S) outside U.

## What this buys in comparisons

Write ℓ = ceil(log₂(2n)), p = K/ℓ, sorting directly for p ≥ 1.
Take independent coins of bias p. For one reference B, solve R(S)
and get all [two-row extension reports](PAIR_ENERGY.md) in expected
O(n) comparisons. Their union certifies at least

    (1/p) E max_{U ⊆ B} [ |S ∩ F(U)| − d(S,U) ]

winners in expectation. Indeed F(U ∩ R(S)) retains all but at most
d sampled hits by unit growth. The usual coin argument amplifies
the sampled score since R(S+x) needs at most two extra rows.

For exp(O(n/ℓ)) prepared entries with their own auxiliary matroids
one can instead use [menu screening](TARGET_SPONSOR.md). For fixed
C and ε and sufficiently large constant K the expected guarantee is

    (1/p) E max [ |U| − d(S,U) ] − εn,

over entries and U with |F(U) − S| ≤ Cn/ℓ. Use U ∩ R(S) as the
hidden subrelease. Its unsampled wins are a subset of those on U.
This costs expected O(n) comparisons after preparation.

## Hidden pairs with shared errors

Suppose a hidden set X of winners has proposed pairs of distinct
rows. Pairs may overlap arbitrarily. In an auxiliary vector
representation each x is a linear combination of its two rows with
both coefficients nonzero, plus an error in a common space of
dimension b. Neither that space nor the pairs are supplied.

For A = S ∩ X let U be the endpoints of its pairs. After quotienting
by S and the error space, the two endpoints of every sampled edge
are parallel or both zero. Each connected component has at least
two vertices. Choose one vertex per component for one set and all
remaining vertices for the other. Both sets span U in that quotient.
Before removing the error space, each set therefore needs at most b
additional rows of U to span after contracting S alone. Extend and
thin to bases. Their intersection has size at most 2b.

Consequently if |A − F(U)| ≤ t in expectation, the one-reference
bound gives at least |X| − (2b+t)/p expected certificates. This
allows collective interference. For example it suffices that A wins
on releasing U together with t additional rows, even if no individual
pair ever reports its intended name by itself. The application still
requires a suitable reference and auxiliary structure. There is no
universal construction here.

[Lean](../../LinearMatroid/DoublePivot.lean) checks persistence and
the two-unit budget from the capacity inequalities, and the rank
bound on missed rows from the separation inequality. The translation
from matroids, sampling and hidden-pair application are written proofs.
Run `python3 -B scripts/check_double_pivot.py` for exhaustive samples
and hidden sets on small binary matrices.
