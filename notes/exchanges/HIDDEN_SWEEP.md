# Discovering a tree of supports through a hidden quotient

A column can use two different explanations. The first is short
and helps us discover useful comparisons. The second can use earlier
columns and gives the graph on which we actually solve the problem.
Both explanations may only exist after an unknown projection.

## Theorem

Minimise in a matroid M with basis B, using a strict price order.
Call B the rows and the other labels columns. Let Lₓ be all rows
cheaper than column x. Supply a pool Dₓ of columns certified cheaper
than x, possibly empty. Fix nonnegative integer bounds d,h,s,k,w.

Suppose there exists a quotient N of M losing at most d ranks.
In other words every spanning relation persists and r(M)−r(N) ≤ d.
For every column x assume the following in N.

* Some h or fewer rows span x together with Lₓ.
* The marginal rank r(Dₓ | Lₓ) is at most s.
* Some set Tₓ of at most k rows spans x together with Lₓ and Dₓ.
  Joining every pair within each Tₓ gives a graph on B of treewidth
  at most w.

Then **expected linear additional comparisons suffice on this order**
for fixed bounds. Only B, the pools and the bounds are supplied.
The quotient and both sets of explanations can depend on the order.
Outside the promise the procedure may report failure, and any answer
returned is exact. As usual arbitrary unweighted search is free.

For empty pools one can take h = k. A slightly less immediate case
has at most c distinct ancestors per column by following pool links
backwards. Then s = c and h = (c+1)k suffice by recursively substituting
the hidden explanations. Even with one parent each, the expanded row
graph can have arbitrarily large treewidth. The parent need not be
given if each column has a public menu of at most c candidates and
some earlier one works. Compare every menu member with its column
and use all earlier ones as the pool. In this case s = c suffices
provided the short row explanations are promised separately.

## Example

Take a square grid. Give each vertex i a private pair of unit rows
with sum vᵢ. Over the rationals put u equal to the all-ones vector.
Include a column u, columns yᵢ = u + vᵢ and for each edge ij a column
xᵢⱼ = u + vᵢ + vⱼ. All columns are cheaper than all rows. Compare
each edge with its endpoints and suppose at least one endpoint yᵢ
precedes it. Use that single predecessor. The quotient by u satisfies
the theorem with d = s = w = 1, h = 4 and k = 2. The remaining
supports are disjoint pairs, since xᵢⱼ can use yᵢ and the pair at j.
In particular the promise only needs a linear number of comparisons
to supply the pools.

The original fundamental graph is complete bipartite. Even after the
given projection the four-row expressions for edges use four rows
and their row graph contains the grid. In fact no bounded-loss
quotient gives the [two-endpoint promise](../graphic/HIDDEN_FRAME.md)
at this reference without predecessors. If it did, further contract
u, spending at most one more rank. On the rows the resulting nullity
is at most the total loss. Every edge still has its four-row expression,
with each of the four recoverable from xᵢⱼ and the other three.
At least two of the four are absent from its alleged two-row support.
Each absent row lies in a circuit on at most six rows by substitution.
The union of such circuits has size at most six times the nullity
by the layer argument below. A growing matching contradicts this.

This example distinguishes the hypotheses. It makes no hardness
claim for other algorithms or other choices of reference.

## Two facts about layers

In a matroid on rows of nullity t, the q dearest members of every
circuit together use at most qt rows. In the dual, take a dearest
greedy basis, remove those labels and repeat on the restriction for
q layers. Each circuit is a dual cocircuit. Its dearest remaining
member enters the layer because all earlier remaining labels lie in
the complementary hyperplane. This also covers circuits shorter
than q.

A second use of layers is algorithmic. In a row matroid J of
nullity t, for each x we can certify a subset Cₓ of Lₓ such that
**simultaneously for every set F of at most q rows dearer than x**

    r_J(F | Cₓ) = r_J(F | Lₓ).                                (1)

In the dual take q+1 successive disjoint bases of the expensive
rows Y = B − Lₓ. Grow a layer by requesting the dearest remaining
row outside its current span. If there is none or it is cheaper
than x, finish the layer, certifying all rows outside that span
among the remaining candidates cheap. Let Cₓ contain all rows
certified cheap. Each request round over all columns takes expected
O(n) comparisons by [set maxima](../../THEORY.md#verification-and-sampling).
There are at most (q+1)(t+1) rounds.

Write Y' = B − Cₓ. Every row in Y' − Y lies in the span of every
layer. Even after removing F, one untouched layer remains. Thus
Y' and Y have the same dual rank, as do Y' − F and Y − F.
Since F is contained in Y, both primal marginals are |F| minus
the same dual rank drop. Enlarging Cₓ within Lₓ preserves equality.

## First discover short expressions

Use the [hidden frame search](../graphic/HIDDEN_FRAME.md#finding-a-bounded-set-of-contractions)
with K = (d+1)h instead of 2(d+1). Start with A empty. In M/A find
an inclusion-minimal set Uₓ of at most K expensive rows spanning x
together with Lₓ, or detect failure, for every remaining column.
Use the same dual layers on B plus x, choosing rows only. The test
is whether x raises dual rank over Y − Uₓ. The collected layers
suffice for all deletions of at most K rows, since one is untouched.
Thus a minimal successful set is contained in the collected rows
and works even with just the certified cheaper rows. Record those
cheaper rows as C⁰ₓ. Minimality here holds with the actual Lₓ too.

If there are failures add the cheapest failed column to A and repeat.
Covered columns stay covered, so additions occur in increasing order.
Just before adding x take the set consisting of A, Lₓ and the hidden
short explanations for A and x. At most K rows beyond Lₓ are used
through the proposed (d+1)st addition. Over this set x raises M-rank
but not N-rank. These sets grow, including the last addition, so
each pivot spends a unit of the nondecreasing rank difference.
There are at most d pivots. The row nullity in M/A is at most d.

## Why even a huge pool needs few expensive rows

Write P = M/A and Q = N/A, retaining A as loops. Q is a quotient
of P losing at most d ranks. Omit contracted columns from the pools.
For each remaining x let

    Wₓ = (Uₓ ∪ ⋃_{y in Dₓ} Uᵧ) − Lₓ,
    a = K(s+d+1),   b = (d+1)a.

We claim |Wₓ| ≤ b. In P the pool has rank at most s+d over Lₓ by
diminishing returns in N and the defect bound. Take a basis of the
pool over Lₓ and let V be the union of its learned supports and Uₓ.
Then |V| ≤ a and Lₓ ∪ V spans the entire pool. For any row i of
Wₓ outside V take a contributing y. Minimality gives

    i ∈ cl_P(Lᵧ ∪ (Uᵧ − i) ∪ {y}).

Substitute Lₓ ∪ V for y and use Lᵧ ⊆ Lₓ. This gives a row circuit
through i with at most K + (s+d)K expensive rows, using only the
pool basis supports in the substitution. Hence i is among the a
dearest of its circuit. Apply the first layer fact in P restricted
to B. This proves the claim.

Find Wₓ by repeatedly taking the dearest remaining row of the union
in its definition, stopping at the first cheap row or exhaustion.
Batch across x. Even a quadratic number of pool incidences costs
only b+1 rounds. The cheap rows thus identified together with C⁰ₓ
and all C⁰ᵧ of its pool are certified cheaper than x.

## Transfer all the hidden explanations at once

Set q = b+k. Apply (1) in P restricted to B, adding the certified
cheap rows from the preceding paragraph to Cₓ. Thus Cₓ ∪ Wₓ
spans x and Dₓ in P. Assume Tₓ contains only expensive rows by
dropping cheap ones. Put F = Wₓ ∪ Tₓ for this paragraph.

Let Z be the union of the q dearest rows of every row circuit in Q.
The row nullity is at most 2d, hence |Z| ≤ 2dq. This set is for
analysis only. Every row in F − Z is a coloop in the restriction
of Q to Lₓ ∪ F, since any circuit there has at most q expensive
members. Consequently going from Lₓ ∪ (F ∩ Z) to Lₓ ∪ F gains
exactly |F − Z| ranks in Q and therefore also in P.

The defect r_P − r_Q is constant on this interval. Enlarging the
upper endpoint by x and Dₓ changes neither rank, so constancy still
holds. Apply it to the test for x over Lₓ ∪ (F ∩ Z) ∪ Tₓ ∪ Dₓ.
This test gives dependence in Q by the hidden promise, hence also
in P. Finally replace Lₓ by Cₓ. By (1) the loss of rank from
contracting the extra cheap rows is constant between Cₓ and Cₓ ∪ F,
even after adding x and Dₓ to the upper endpoint since they are
already spanned. The same test therefore still gives dependence.

We have proved that for every x there exists an explanation over
Cₓ ∪ Dₓ in P using just Tₓ ∪ (F ∩ Z). These supports have row
treewidth at most w+2dq by adding Z to every hidden bag. Search
for any such bounded-width explanations by rank tests with the
known cheaper sets. No knowledge of Q, Z or Tₓ is required.

## Finish

Run the [support sweep](SUPPORT_SWEEP.md) with rows B in P.
The list has size at most |B| and contains the entire optimum of P.
Its excess over rank is at most d, so reversed dual greedy takes
at most d minimum or maximum searches on the list. Winners of P
lift to M by diminishing returns. Complete by selecting the cheapest
rank-increasing label at most d times. Cap each promise-dependent
loop and report failure if a bound or certificate search fails.

[LocalTransfer.lean](../../LinearMatroid/LocalTransfer.lean) proves
the two rank transfers for arbitrary masks, including the extension
by spanned labels. [The binary check](../../scripts/check_local_transfer.py)
tests the pivot search, window sizes, row rank equality and existence
of the lifted certificates. The size proofs, graph search and full
algorithm remain written arguments.

[Pool pivots](../graphic/POOL_PIVOT.md) dispense with the short preliminary explanations for arbitrary pairs and public bag families.
