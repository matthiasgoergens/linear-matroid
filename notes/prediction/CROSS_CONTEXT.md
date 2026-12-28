# Learning how blocks interact from a random cut

**Update.** [One cut suffices](../cuts/RELEASE_CONTEXT.md) and the bound now
holds simultaneously for all releases from B. The two-cut proof below
provides the toggle estimate used in the stronger result.

Start with **any basis B and any partition into blocks** of an
arbitrary matroid. Can we solve one local problem per block and
combine the answers? Using B unchanged outside each block can make
almost every prediction wrong even when all interaction passes
through one rank. We can learn which contractions to use instead.

Write Bᵢ for the rows (members of B) in block i, Xᵢ for its outsiders.
Subscripts on sets of blocks denote unions. Colour blocks by fair
independent coins, giving sides R and T. Define F(R) as the minimum
basis with B_T forced in and X_R deleted. It optimises just the rows
on R against outsiders on T. Put

    k(R) = |F(R) − B|,       K = E k(R).

**Theorem.** Using the two answers F(R), F(T) and one ordinary minor
solve per block on at most the labels of that block, we obtain a
rank-sized prediction P for the true optimum G with

    E |P − G| ≤ 8K.

There is no charge for the size of a block, the number of blocks,
or the number of possible crossing exchanges in this error bound.
The directions of all optimisations use the original weight order.

**Consequence.** For expected linear comparisons on arbitrary matroids
it suffices to choose B and the partition in expected O(n) comparisons
with K ≤ n/4096 in expectation on each input, and solve the resulting
block problems in expected O(n) comparisons in total. Bounded-size
blocks suffice for the latter. Neither K nor any individual error
has to be recognised. The two cut solves are paid for in the proof
below. We do not have such a choice for every matroid.

## Algorithm

Use F = F(R) to predict the T side. Write Z = F − B, so Z ⊆ X_T.
For every i in T contract F − Bᵢ and solve on

    Lᵢ = Bᵢ ∪ (Xᵢ − Z).

Delete everything else. Keep only the local answer Pᵢ of size |Bᵢ|.
In particular, the contracted labels in Z are **not** output here.
Repeat with the colours interchanged using F(T) to predict R.
Take the union. Each local rank follows because the contracted labels
together with Bᵢ form a basis. As in [prediction and repair](../repair/PREDICT.md),
the union may be dependent.

## The basic loss estimate

In a matroid with basis I, let L contain I and let U be disjoint
from L. Of the winners on L at most z disappear on L ∪ U, where z
counts the U winners on I ∪ U. Indeed winners on L ∪ U survive
restricting to either side containing them, and the rank stays |I|.

Apply this after contracting a subset of a basis. A free winner
continues to win when we undo contractions and let the formerly
contracted labels compete normally, because its greedy test now
conditions on a smaller set.

For instance, let H be the ordinary answer on T after contracting
B_R and deleting X_R. At most k(T) members of H fail globally.
Apply the estimate with I = B_T, L the T labels, U = X_R, then
undo the contractions. This already proves a two-block bound.

## Paying for all the T blocks

For i in T put Uᵢ = X_T − (Xᵢ ∪ Z). Let zᵢ be the number of Uᵢ
winners on Bᵢ ∪ Uᵢ after contracting F − Bᵢ. These are analysis
quantities. The basic estimate shows that at most zᵢ members of Pᵢ
fail on Lᵢ ∪ Uᵢ in this projection.

Put C = F ∩ B_R. Let J solve on all T labels after contracting
only C. Undoing contractions shows that every surviving member
just counted belongs to J. Indeed the other contracted labels
are exactly B_T − Bᵢ and Z, which finish filling T on release.
Also H ⊆ J by the same argument, and |J| = |H| + k(R), since
C together with B_T and Z is a basis. Consequently

    |P_T − G| ≤ k(T) + k(R) + ∑_{i in T} zᵢ.                   (1)

It would be too expensive to charge the full cost of the cut once
for each block. The next inequality is the key.

## Move one block across the cut

For each i in T,

    zᵢ ≤ |Bᵢ − F(R ∪ {i})| + |Z ∩ Xᵢ|.                         (2)

To see this, compare the old cut with the one moving i to R.
In both contexts contract B_T − Bᵢ. The old cut also contracted
Bᵢ. The move releases Bᵢ and deletes Xᵢ. Among the old free winners
keep

    D = C ∪ (Z − Xᵢ).

Temporarily restrict the new free labels to D ∪ Bᵢ ∪ Uᵢ.
All D labels win here, since the move undoes contractions and
deletes competitors. The zᵢ outsiders counted above win here too.
Their previous projection contracted all of D and Z ∩ Xᵢ in
addition to the common contractions. Releasing D and removing
Z ∩ Xᵢ can only help them. They are disjoint from D.

The remaining rank is at most |B_R| + |Bᵢ|, and
|D| = |B_R| − |Z ∩ Xᵢ|. Counting seats gives (2) in the temporary
restriction. Restoring all other competitors cannot help any Bᵢ
label. This proves (2) for the actual new cut.

For fair coins, toggling i preserves probability. Hence

    E ∑_{i in T} |Bᵢ − F(R ∪ {i})|
      = E ∑_{i in R} |Bᵢ − F(R)| = K.

The second terms in (2) sum to k(R) on the original cut. Thus
(1) costs at most 4K in expectation. Exchanging R and T gives 8K.

## Why the auxiliary solves are affordable

Use [one level of two-sided repair](../repair/REPAIR.md#alternate-directions-before-recursing)
on each cut problem with its known reference rows, at rate 1/16.
On size m and reference error k the four exact children have
expected total size at most m/8 + 64k. The active sets B_R ∪ X_T
and B_T ∪ X_R partition the ground set. The two cut solves therefore
cost at most n/8 + 128K in expected child size together.

Dualise the original problem first if necessary to get rank at most
n/2. After prediction the [three-call repair](../repair/PREDICT.md#the-three-sizes)
costs at most 37n/48 + 19 · 8K in expected child size. The combined
bound is

    43n/48 + 280K ≤ 31n/32    when 4096K ≤ n.

All filters and block work cost expected O(n) locally under the
hypothesis. As usual, define the recursion tree with mathematical
answers first, using fresh coins at each node. Its expected mass
decays geometrically, giving almost sure termination and expected
linear comparisons. There is no need for a deterministic bound on
the size decrease at every child.

## A rank-one example where the choice matters

Take the binary matrix [I | A] with q rows, A all ones, and pair
row i with outsider i. Put all outsiders first. Using B outside
each pair predicts all q outsiders, although only one wins.
The crossing improvement graph even has a perfect matching for q ≥ 2.
Yet every nontrivial cut has k(R) = 1. In the new algorithm the
one outsider adopted by F makes the remaining copies loops in each
corresponding projection. This explains why the auxiliary winners
are used as contractions even when omitted from the predictions.

More generally, in a representation [I | A] the cut cost k(R) is
exactly the [minimum completion rank](../layouts/ORDERED_MATRIX.md) on rows B_R
and columns X_T, specifying only entries where the outsider is
cheaper. Thus a low-rank perturbation of a block diagonal matrix
on the specified positions suffices, without supplying the perturbation
or even a representation to the algorithm. For abstract matroids
the definition by two cut minors works unchanged.

## Verification

[Lean](../../LinearMatroid/CrossContext.lean) proves the greedy loss
estimate, lifting, overlap accounting, the rank count for the
one-block move, the fair toggle identity and recursive budget.
The instantiation of the masks in the block algorithm and the
probabilistic composition are written proofs. [The check](../../scripts/check_cross_context.py)
enumerates every cut on 1,000 random binary examples and nine
rank-one examples, testing the intermediate inequalities and the
averaged side bound.
