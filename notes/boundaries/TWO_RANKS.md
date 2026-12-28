# Combining two rank functions without sorting

[Chain pivots](CHAIN_PIVOTS.md) extend the linear bound to every
fixed number of rank functions. The two-function case below gives
the stronger reduction to disjoint selections.

**Theorem.** Suppose M, N₁ and N₂ are matroids on the same labels and

    r_M(S) = min(r₁(S), r₂(S))    for every S.

Given the two unordered greedy bases of N₁ and N₂ for the same strict
weight order, we can recover the greedy basis of M with O(n) additional
comparisons. All the additional work on weights consists of ordinary
selection on disjoint sets. The number of switches between the two
minimisers along the actual prefixes is unrestricted.

Thus linear comparisons suffice whenever both factors have linear
comparison algorithms. They can use different methods. The theorem
also holds when the formula is only known on the ideals of an already
learned comparison order. We minimise, breaking ties by label.

## The two answers give a partial order

Write H₁,H₂ for the answers. For each i, each b in Hᵢ and x outside it
for which Hᵢ − b + x is a basis of Nᵢ, record b before x. No new weight
comparisons are needed. These constraints hold in the true order and
they suffice for Hᵢ to be greedy in **every** linear extension. Indeed
each outside label is spanned by the cheaper members of its fundamental
circuit, so the basis fills every prefix to rank. Include any earlier
comparison constraints used in the hypothesis.

Now every ideal P (downward closed set) can come first in an extension.
Consequently

    r_M(P) = min(|H₁ ∩ P|, |H₂ ∩ P|).                            (1)

From here on only (1) matters. Even the two matroids can be dispensed
with if a pair of masks satisfying (1) is available. Unweighted search,
including finding an arbitrary topological order, is free in this model.

Labels in both answers always win. Labels in neither always lose.
Call H₁ − H₂ red and H₂ − H₁ blue. If a reds and b blues have appeared,
the disagreement labels have contributed min(a,b) winners. The next
red wins exactly when a < b, and the next blue exactly when b < a.

## Algorithm

Take any topological order and simulate this counting rule. For each
colour separately, write the labels in encounter order with a 1 for a
win and a 0 for a loss. Cut immediately before each 1 preceded by a 0
in that colour's word. Each resulting block has some ones followed by
zeros, allowing either count to vanish.

For each block with k ones take its k cheapest **actual** labels. Add
the common winners. This is the entire algorithm. The words in the
simulation do not require learning even the order inside one colour.

## Why a made-up order works

All linear extensions are connected by adjacent swaps of incomparable
labels. To see this, move the desired first label to the front. Every
label it passes is incomparable with it. Repeat on the remainder.

**Opposite colours.** If both are available after the same ideal, a
and b cannot be equal. At a tie neither alone would raise rank, but
both together would raise it by one, violating submodularity. Away
from a tie, swapping an adjacent red and blue leaves both decisions
unchanged. Common winners and losers also commute with everything
whenever a swap is legal.

**Same colour.** The positional word stays fixed because the sequence
of colours stays fixed. Two consecutive red arrivals in the full order
cannot have decisions 01. After one red loses, a has only increased and
b has stayed fixed. The same holds for blue. Thus two labels swapped
this way never straddle a block boundary.

It follows that the two words and the **set of labels of each block**
are invariant under every legal swap. In the true extension the ones
in a block precede its zeros, which proves the selection rule. In
particular the total input size to selection is at most |H₁ △ H₂|.
The same argument works if the masks have different sizes.

## Two laminar families suffice

Cover all cyclic flats of M by two laminar families. Give each family
the actual ranks as upper quotas and cap the root at r_M(E). The two
quota matroids are relaxations. For any S, close S in M and remove
all coloops in that restriction. The remaining cyclic flat F satisfies

    r_M(S) = r_M(F) + |S − F|.

Indeed the removed coloops all belong to S since S spans the closure,
and removing each costs exactly one rank. The family containing F
bounds its rank on S by the right side. This proves the theorem's
hypothesis. Two calls to the [laminar solver](../heaps/DIRECT.md) and disjoint
selections therefore suffice. Equivalently the graph joining intersecting
incomparable cyclic flats need only be bipartite. There is no prescribed
order between the two families. Compare [switching solvers](../repair/RUN_REPAIR.md).

More generally, each cyclic flat need only have its rank preserved by
one of two cheap matroid relaxations. Conversely the pointwise minimum
hypothesis implies this coverage immediately. Having M-independent
sets equal to the intersection of the two independence systems alone
does not ensure the rank identity. For example, let each relaxation
forbid a different singleton as a loop and otherwise be free on two
labels. Their common independent sets have rank zero but each total
rank is one.

## Why some more comparisons are necessary

Take consecutive groups L, X, C of sizes k+1, 2k, k+1 for k ≥ 1.
Both relaxations have root cap 2k+1. The first has a cap of 1 on L,
the second a cap of k+1 on L ∪ X. M imposes both. Its rank on S is

    min(|S|, 1 + |S − L|, k+1 + |S ∩ C|, 2k+1),

the required minimum. Put L before X before C and fix the orders on
L and C. H₁ consists of the first of L and all of X. H₂ consists of
all of L and the first k of C. Every choice of k winners from X is
still possible, so even with the two answers the worst case needs
Ω(k) comparisons by counting.

## Evidence and open direction

[TwoRanks.lean](../../LinearMatroid/TwoRanks.lean) proves the red acceptance
rule, the submodularity obstruction at a tie and invariance of both the
tagged word and the multiset of label/block pairs along sequences of
legal swaps. It tracks one colour at a time after suppressing common
labels. Connecting the matroid solvers to this trace, connectivity of
linear extensions and the final selection cost are paper arguments.
[scripts/check_two_rank.py](../../scripts/check_two_rank.py) checks the construction on binary
examples, mixed products and selection gadgets using sorted reference scans.

This gives another target for the general problem. Learn a partial
order in linear comparisons under which rank on the ideals is the
minimum of two modular counts. Exhaustive search for the masks is free.
One may even do this separately on the [swap components](../exchanges/SWAP_COMPONENTS.md).
A universal way of achieving such a representation is unknown.
