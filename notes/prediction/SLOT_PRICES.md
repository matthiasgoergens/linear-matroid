# The cheapest claimant of a winning slot is a winner

The [cycle obstruction](REGION_SLOTS.md#two-cycles-with-a-single-minority-label)
disappears if we price a slot by its cheapest eligible label.
There are two consequences. We can certify winners without a
minority promise, and we can sample votes without neighbourhood
expansion.

## A one-sided rank reduction

Let N be any matroid on slots. A physical label x may use any
slot in a list Γ(x). The physical matroid M allows sets of labels
with distinct representatives independent in N. No home edges,
groups or disjoint rows are needed here. Discard unreachable slots.
Order labels strictly from cheap to dear, breaking ties by ID.
Price a slot by its earliest claimant and break remaining ties by
slot ID. Compute the greedy slot basis Y and return the **set**
X of labels pricing those slots.

**Theorem.** X is contained in the physical greedy basis G.
If F(S) = rank_N(Γ(S)), where Γ takes unions, then

    |X| ≥ F(E)/max_x F({x}) ≥ rank(M)/max_x F({x}).

Ignore rank zero. In particular with list length at most D this
certifies at least a 1/D fraction of the rank.

**Proof.** The slots priced up through a prefix S are exactly Γ(S).
Thus x prices F(S+x)−F(S) accepted slots when S consists of the
strictly earlier labels. If x loses, adding it to the greedy
independent set so far violates an [independent representatives
inequality](REGION_EXCHANGES.md#scattered-summands-of-a-group-rank-function).
There is a subset T of those earlier winners with

    |T| ≤ F(T) ≤ F(T+x) < |T|+1.

By integrality its marginal is zero on T and hence on S by
submodularity. This proves the inclusion. Each positive increment
is at most F({x}) and the increments sum to F(E), proving the bound.

In fact this proof applies whenever the independent sets are given
by |I ∩ S| ≤ F(S) for an increasing normalised integer submodular
function F. The same tight-set proof gives a matroid. Any cheap way
of finding the support of its greedy increments gives certificates.
Taking F to be ordinary rank is circular. The point is to find an
easier F with bounded singleton values.

For O(n) slots, [batched set minima](../../THEORY.md#verification-and-sampling)
take expected O(n) comparisons even for dense lists. Each comparison
in N then costs at most one original comparison. For example, with
free N (ordinary transversal matroids), just take the cheapest
neighbour of every slot. With partition quotas use selection per
part. A linear slot solver and bounded singleton ranks give a
Borůvka step in the comparison model. This alone does **not** prove
a linear algorithm for the class. Contracting X can couple rows
because a certified label may still have several possible assignments.
Fixing any one assignment could destroy the optimum extension.

## Local votes with small outward boundary

Now suppose each label has its own eligible home slot. Identify
slots with their home labels. Then |Y| = |G| since every independent
slot set can use its home labels. The theorem implies

    Y ⊆ Γ(X) ⊆ Γ(G),    |Y △ G| ≤ 2 |Γ(G) − G|.

Thus if N is easy we can repair from Y without any voting groups
at all. With P as in [regional voting](REGION_VOTES.md), the cost
beyond pricing and solving N is expected O(n + P |Γ(G) − G|).

Even when N is expensive, suppose it is a direct sum of rows with
the dispersed coverage of that note at a = L. First compute all
prices. Use the seven passes on slots in that fixed order. Their
analysis only needs the full row answers to have small error and
the order to stay fixed in all minors. In particular **do not**
reprice when a slot is contracted or deleted. A price is still a
reference to the original label. If k is the total minority count
of G over the voting groups, expected comparisons for exact
optimisation after repair are

    O(n + P(k + |Γ(G) − G|)).

With lists inside groups of length at most D, the boundary in a
group of size d containing c winners is at most min(d−c,(D−1)c).
For constant D this gives expected O(n + Pk) comparisons without
any expansion requirement. Cross-group list entries from winners
to losers can simply be added to the charge. For dense lists with
large boundary the [reversible assignment](REGION_SLOTS.md) test
can be preferable.

On the two cycles every nonloop row i prices its A slot from Aᵢ₋₁,
earlier than either claimant of its B slot. Thus the slot answer
differs from G in just two places and the distinct claimants give
**all** of G. The original home votes missed every winner.

[Lean](../../LinearMatroid/RegionSlots.lean) checks the positive
slot increment implication given a blocking witness for a loss,
a separate exchange inequality and the distance calculation.
The independent representatives theorem, summation, voting and
algorithmic bounds remain written proofs. A [regression](../../scripts/check_region_slots.py)
tests the inclusion on 98,304 four-label list systems with orders
and two rank-one rows, and checks the corrected cycle prices through
group size 100.

[Middle copies](MIDDLE_COPIES.md) classify the two-unit case with
matroid support. Two easy support passes can leave an arbitrary minor.
