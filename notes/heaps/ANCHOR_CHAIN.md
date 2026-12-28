# Combining arbitrary local basis solvers with one nested heap

[Local free product errors](../structure/FREE_MERGE.md) add across ordered splits.
Sublinear power bounds on balanced splits give expected linear
comparisons, including for typical random triangular binary matrices
on every weight order.

[Selective meld](SELECTIVE_MELD.md) lets the winners on one
side compete with the losers on the other. This handles arbitrary
trees of direct sums and free products at linear comparison cost
above uniformly linear leaf solvers.

Minimise in a fixed strict order. Resolve ties by label. Only weight
comparisons cost anything. An **anchor** here is a set in a chosen chain

    ∅ = A₀ ⊂ A₁ ⊂ … ⊂ Aₖ = E.

**Composition theorem.** Suppose every cyclic flat is comparable by
inclusion with every anchor. Solve the k disjoint factors
(M | Aᵢ) / Aᵢ₋₁ independently. From their unordered winning sets, one
[nested quota solve](DIRECT.md) with at most 35n further comparisons
gives the global optimum. Thus any number of factors with a common
linear comparison bound still cost linear comparisons. This includes
free products with different kinds of factors.

A weaker, order-dependent hypothesis suffices. Even without it there
is a free check of whether the output is correct.

## The compiler

For each block U minus J between consecutive anchors J,U let W be
the set of local winners and L the set of local losers. In block order,

1. insert L, then discard the most expensive items until at most r(J)
   items remain,
2. insert W.

Finally cap at r(E). All discards are silent. The only requested output
is the final set. This is a nested instance with quota r(J) on J ∪ L.
The local losers get a chance to compete with earlier items. A local
winner can itself be displaced later.

For example take two successive rank-one uniform factors on pairs,
with weights (8,9) and (1,2). The local winners are 8 and 1. The local
loser 2 displaces 8 at the second block's cap. The answer is {1,2}.

## Exact calculation for arbitrary anchors

Fix a cheap prefix P. Let a be the number of its labels currently held,
m its size in the next block, and w the number among those m who are
local winners. By greedy on the minor,

    w = r(J ∪ (P ∩ U)) − r(J).

The new count is

    min(a + m − w, r(J)) + w = min(a + m, r(J) + w).

The final cap is redundant because the last block adds at most its rank
increment after capping. Expanding the recurrence gives the final count

    b(P) = min over consecutive J,U of r(J ∪ (P ∩ U)) + |P − U|.

The initial term |P| is redundant for nonempty E by the first block.
The empty instance returns the empty set. Every term dominates r(P).
The output H has size r(E), by taking P = E. **If H is independent
then it is optimal**, since independence forces equality at every prefix.
Conversely, a dependent H cannot be an optimum basis. This test needs
no weight comparisons. The compiled quotas depend on the order and
need not be valid constraints on all bases of M.

For a set F write c(F,P) = r(F) + |P − F|. The term from J,U is the
minimum of c(F,P) over J ⊆ F ⊆ U. Indeed J ∪ (P ∩ U) attains it,
and for any such F adding the labels of (P ∩ U) − F costs at most
their count. Thus the compiler is exact **if and only if** each prefix
has at least one minimiser of c lying between consecutive anchors.
The minimiser need not be the same across prefixes.

There is always a cyclic flat attaining r(P). Close P and remove the
restriction coloops. Each removed coloop belongs to P since P spans
the closure, so the drop in rank exactly pays for the missing labels.
This proves the composition theorem. It also gives a converse for a
fixed chain required to work in every order. For a cyclic flat P, the
unique minimiser is P itself. Missing any element of P costs strictly
more than the rank lost, since the first removal loses no rank. A strict
superset increases rank by flatness. Put P first to force its inclusion
in one of the intervals.

For adaptive chains the comparability condition can fail extensively.
For example closures of any collection of actual cheap prefixes work.
For any P choose the bounding sampled prefixes. The lower closure adds
no rank to P and the upper contains P. The issue is the comparisons
needed to discover useful anchors.

## Selecting one path through many forks

Here is a sufficient structural test that allows unboundedly many
successive layers of crossing cyclic flats, even if the rank increments
and sizes differ throughout the chain. Start with anchors comparable
with every cyclic flat. In a block J,U put q = r(U) − r(J). Select the
q cheapest labels T of U − J. Keep both endpoints. Among the interior
cyclic flats retain just those F with

    |T ∩ (F − J)| > r(F) − r(J).

**Pruning lemma.** A discarded F can never beat both endpoints for
any prefix. If the block prefix is contained in T, its count inside
F − J is at most the relative quota, so J does at least as well.
If it contains T, it already has at least r(U) − r(F) labels of U − F,
so U does at least as well. These two cases exhaust the prefixes.

If the survivors in each block form a chain, join these chains and
the anchors. Simply impose their actual upper quotas and solve once.
The surviving constraints bound the selected count in every P by r(P)
by the pruning lemma, and all true independent sets satisfy them.
The total selection cost is linear since the original blocks are disjoint.
An adaptive test can check the chain condition before the final solve.

A weight-independent sufficient condition for this algorithm is that
every incomparable pair F,G internal to a common block satisfies

    q + |(F ∩ G) − J| ≤ (r(F) − r(J)) + (r(G) − r(J)) + 1.

Both surviving would require two strict integer excesses, while T can
contribute at most the left side to their combined count. In particular
this condition holds if incomparable interior cyclic flats have cyclic
meet J and join U. Their intersection has rank r(J) plus its size outside
J, since everything outside the cyclic core is a restriction coloop.
Their union has rank r(U), so submodularity gives the inequality even
without the +1. This includes a sequence of intervals whose interiors
are disjoint unions of mutually incomparable chains. Only one branch
per interval can matter. There is no height bound on the discarded
branches across the sequence.

## Checks and limits

[Lean](../../LinearMatroid/AnchorChain.lean) checks the scan-to-envelope
identity, recovery of labels from prefix counts, and the two numerical
pruning lemmas. The matroid interpretation and comparison reduction
are written proofs. Run `python3 -B scripts/check_anchor_chain.py` to check
the prefix formula and returned labels on all Vámos orders, binary
instances with both fixed and order-dependent anchors, and mixed free
products with and without pruning. The scans in the checker simulate
local solvers by using the known test order. A single Vámos factor
checks the interface only. The mixed products exercise interactions.

The trivial chain ∅, E always works but leaves M itself to solve.
Arbitrary splitting can give a dependent answer. For example let two
parallel pairs be {a,b} and {c,d}, put {a,c} at the middle anchor
and order the labels a,b,c,d. The first block is free and the second
has rank zero. The compiled output {a,b} fails the independence test.
The open task is to find cheap anchors with easy factors, or bound
the cost of repairing an unsuccessful choice.
