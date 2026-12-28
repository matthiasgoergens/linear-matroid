# Batching reciprocal exchanges

At the optimum F, match a winner x and a loser b if each is the
other's preferred exchange partner. A winner prefers its cheapest
replacement, a loser prefers the most expensive winner it can evict.
These choices refer to all exchange partners in the current matroid.
Use strict increasing order. A label with no partner stays unmatched.

**Batch lemma.** Take any subset of the reciprocal pairs. Deleting
their winners, contracting their losers, or doing both gives the same
lifted optimum. Swap every selected pair and leave everything else
alone. In particular the matching gives a whole family of bases with
independent binary choices.

Deleting just x brings in b by the fundamental cocircuit rule. Deleting
more of the selected winners preserves this new winner by greedy
monotonicity under restriction. All surviving old winners stay too.
The replacements are distinct and fill the old rank, proving equality.
Apply the same proof in the reversed dual for contraction, restoring
contracted labels in the lift. Either resulting optimum is feasible
with both constraints, which proves the last case.

**A limitation.** Mixing directions on different pairs can fail.
In a binary representation take the four columns in increasing order

    x₁ = (1,0), x₂ = (0,1), b₁ = (1,0), b₂ = (1,1).

The x's win and each is reciprocal with its indexed b. Delete x₁
and force b₂. The other winner is x₂, although independent undoing
of these two swaps would have predicted b₁.

## An identity for every batch size

Use the [random release notation](MUTUAL_RELEASE.md). In a sample S
let m(S) count reciprocal pairs of the sampled minor oriented with
winner in X and loser in B. At the bottom, form the residual improving
graph at F(S) on nonsensitive, unreleased labels. For each j let Nⱼ(S)
count choices of j rows U and j outsiders V such that **within the
induced graph on U and V** the cheapest improving neighbour of each
row and the dearest improving neighbour of each outsider define the
same perfect matching. No condition is imposed on edges leaving U,V.

Then for every j, including zero,

    E Nⱼ(S) = (cd)^j E binom(m(S),j).

In particular this counts individual residual edges at j = 1. Larger
j count compatible groups, which need not be induced matchings.

**Top to bottom.** Select j counted pairs at T and remove all their
endpoints from T to form S. Write U for the old reference rows, V for
the outsiders. The batch lemma gives identical lifted optima at S,
S ∪ U and S ∪ V. Hence all selected endpoints are nonsensitive at S.
Now release just x in V from S ∪ U. This amounts to deleting every
other selected winner from the top, so by the batch lemma it swaps in
x for its partner b. Thus b is its most expensive available exchange
at the bottom. Reversing directions from S ∪ V shows x is the cheapest
replacement for b.

**Bottom to top.** Releasing U alone leaves F(S) unchanged. There is
no new improving exchange, since all new labels are rows and none is
sensitive. The same holds for V alone. From S ∪ U, adding any x in V
individually displaces its matched row. No previously sampled row can
compete for this swap by nonsensitivity of x. On adding any subset
of V, all individually displaced rows remain rejected by greedy
monotonicity. Since the old basis remains feasible and the displaced
rows are distinct, rank forces exactly the indicated swaps. The
reversed dual proves the corresponding statement from S ∪ V. Thus
at T = S ∪ U ∪ V freezing either endpoint of a selected pair undoes
exactly its swap. This inverts the first construction. The ratio of
bottom mass to top mass is (cd)^j, giving the formula.

[MutualBatch.lean](../../LinearMatroid/MutualBatch.lean) proves the two
one-sided batching implications directly from greedy rank tests given
the single-label outcomes and cardinality budgets. Duality, pairing
and the probability calculation are written arguments.
[scripts/check_mutual_batches.py](../../scripts/check_mutual_batches.py) independently
enumerates top pair subsets and bottom choices and checks the bijection
and weighted counts in every degree on small binary examples.

[Reciprocal pairs and median selection](../structure/RECIPROCAL_WIDTH.md) uses all
reciprocal pairs of the true optimum without a reference basis.
