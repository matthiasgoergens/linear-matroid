# Choosing a different sample in every block

[Deletion spans](DELETION_SPAN.md) protect all near-complete pieces
in a single call with a linear factor in the omission allowance.

[A shared pilot](SHARED_PILOT.md) lets local pieces pass the cap
test after conditioning on a common set with unknown omissions.

The [single sample](ROW_ANCHOR.md) can be forced to pay for the
same expensive demand in every colour. A remedy is to let different
parts of the answer avoid different colours. We can do this in just
**two cell spans** even with overlapping blocks, different cost
limits and a growing number of colours. Purchases are still optimised
globally, so overlapping demands are paid for together.

## A simultaneous guarantee

As before, group i has a public set Cᵢ of comparison cells. The
active cells X are the true comparisons on n labels. Write
C(W) = ⋃_{i in W} Cᵢ and g(W) = f(X ∩ C(W)) for a known normalised
monotone integer submodular f. We can charge any public benefit
to the final union of groups, counting each group once.

Give any public family of blocks B of groups. For each specify
positive integers a_B and t_B. Call a piece U ⊆ B affordable if

    |B minus U| < a_B      and      g(U) < t_B.

**Theorem.** In expected

    O(n log₂(2 + (Σ_B a_B² t_B)/n))

comparisons on each fixed input we can identify every affordable
piece, compute the exact cost of every union of such pieces and
return spanning true cells for each union. A block can be skipped.
All these answers are available on every run. Only weight comparisons
are charged. The lists can be exponentially long.

The actual search includes additional pieces. Within each block
colour its groups independently and uniformly with a_B colours.
We learn every piece below the cap that contains at least one
whole colour class, allowing empty classes. An affordable piece
always qualifies because its omissions cannot hit all classes.

For a partition of m ≤ n rows take two colours and t_B = D |B| + 1
for fixed integer D. A hidden solution may omit **one arbitrarily
expensive row in every block** and skip arbitrary blocks. If its
retained part in each used block costs at most D |B| in isolation,
we can compete with it exactly in expected linear comparisons.
There is no bound on the costs of the full blocks. More generally
a bounded number of omissions per used block works. For the same
caps on all nodes of a balanced binary hierarchy the comparison
bound is O(n log log(4+n)), allowing the choice of scale to vary
across the tree after seeing the comparisons.

Even on one block the batching helps. If g(all) = O(n), set the cap
above it. For any a we obtain all the colour offers and hence the
[trimmed penalty guarantee](ROW_ANCHOR.md#the-comparison-problem)
in expected O(n log(2+a)) comparisons. The separate calls there
cost O(an log(2+a)).

## First span

Index tasks j by a block and one of its colours. Write Sⱼ for the
groups of this colour, Bⱼ for the block and fⱼ(A) = min(t_B, f(A)).
Truncating preserves diminishing returns. Use [cell spanning](CELL_SPAN.md)
on the sum

    F(A) = Σⱼ fⱼ(A ∩ C(Sⱼ)).

Its value is at most Σ_B a_B t_B. Let P ⊆ X be the report.
Every summand attains its full active value since none can exceed
that value. Thus Pⱼ = P ∩ C(Sⱼ) spans the active sample in fⱼ.
The restriction to C(Sⱼ) matters. Cells learned for another task
might not be demanded by this sample.

## Second span

Freeze those reports and use fresh coins for the sum

    H(A) = Σⱼ Σ_{i in Bⱼ minus Sⱼ}
             [fⱼ(Pⱼ ∪ (A ∩ Cᵢ)) − fⱼ(Pⱼ)].

Each term is again a normalised monotone integer submodular cost.
Let Q ⊆ X be the resulting report. For each task and U between
Sⱼ and Bⱼ form

    Y = Pⱼ ∪ (Q ∩ C(U minus Sⱼ)).

It is a subset of the true demands of U. By equality term by term
and [replacement under extension](ROW_ANCHOR.md#two-cell-spans-suffice)
we have fⱼ(Y) = min(t_B, g(U)). Hence **f(Y) < t_B** is an exact
test of being below the cap, and on passing we have f(Y) = g(U).
Truncation is now gone. Reports from different passing pieces
remain spanning when combined by union in the original f, since
each replacement preserves value in any common extension. We can
use multiple pieces from the same block as well.

For a task the active sum in the second call is the sum of all
outside marginal costs at its sample for the truncated group cost.
A group is sampled independently with probability 1/a_B. Swapping
its inclusion as in the single sample proof, the expected sum is
at most (a_B−1)t_B. Dependence between tasks is harmless. Thus
E H(X) ≤ Σ_B a_B(a_B−1)t_B. Conditional comparison bounds and
concavity of log give the theorem.

## A binary example defeating every global colour with high probability

Fix k ≥ 2. Use b disjoint coordinate blocks, each with one z and
l coordinates x₁,…,xₗ. Choose positive even c ≤ l/(10k). Inside
each block let u be the sum of its x coordinates. Across all
blocks let Z be the sum of their z coordinates. Take the following
outsiders per block over GF(2).

* The c dense vectors u+xⱼ for 1 ≤ j ≤ c.
* The l−c vectors xᵢ+Z for c < i ≤ l.
* A copy of z.

These form another basis. Eliminate Z with the copies of z. On
the first c coordinates in each block the dense matrix is I+J
where J is all ones, and (I+J)² = I. Guess the coordinate basis
with empty transcript and fundamental eligibility. Use a comb
starting with z and adjoining the x coordinates successively in
each block, joining the combs by an arbitrary binary tree.

Put the dense outsiders first, then all x rows, then all xᵢ+Z
outsiders, then all z rows, then their copies. Any retained z
forces hits on **all** b(l−c) middle outsiders. Each such outsider
needs at least one purchase regardless of the holes forgiven.
This costs more than all m = b(l+1) row benefits for large l.
For any fixed a ≥ 2 the probability that some global colour avoids
all z rows is at most a(1−1/a)^b. Thus with high probability no
global colour offers a positive objective.

Instead choose all x rows in each block. In isolation forgiving
z and the first c rows allows c purchases at the block root,
costing at most 1+c+kc altogether. Two local colours and t_B =
|B|+1 always suffice. The union has score at least b(l−1−c−kc),
linear in m. By [slot merging](SLOT_MERGE.md) and the
[largest optimum rule](ROW_ANCHOR.md#recovering-actual-purchases)
this yields a certified prediction after removing forgiven rows.
Meanwhile the original slots for each dense vector in its comb
are singletons because of z. For c proportional to l the
pre-merge hit count in slots is Θ(bl²). These are separations
of guarantees on the specified preparation, not lower bounds
against other algorithms for this matroid.

## Scope

The theorem does not supply the blocks. If the profitable rows
share a large cost globally but every small block must repay it
in isolation, the required sum of caps may be superlinear. Large
blocks can instead contain many expensive omissions. We still
lack a universal way to avoid both losses.

[Lean](../../LinearMatroid/LocalAnchor.lean) checks truncation, summing
costs, recovering each summand, removing the cap after conditional
replacement, and combining reports. The comparison and probability
arguments are written proofs. [The checker](../../scripts/check_local_anchor.py)
uses overlapping groups and blocks, varying caps and binary vector
ranks. It checks affordability and 90,399 combined offers over
1,000 seeded instances.
