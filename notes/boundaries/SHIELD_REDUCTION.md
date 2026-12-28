# Finding the cheapest common contraction can encode optimisation

[Extra contraction rank](SHIELD_MARGIN.md) measures exactly the
majority margin for series pairs and the longest known chain for
graphic pair requests.

Use the [common contraction problem](SPAN_DELAY.md) with C empty.
We know a partial order P on unmarked U and marked X. Compare **only
unmarked keys**. At the resulting transcript Q we want a set W with

    x ∈ cl(W ∪ Aₓ(Q))  for every mark x,
    r(W) ≤ max over extensions of P of the number of marked winners.

Here Aₓ(Q) consists of the unmarked strict predecessors of x. We call
such a W a shield within budget. All unweighted work is free. The budget
is attainable by sorting U. [Adaptive splitting](ADAPTIVE_SHIELD.md)
can often do better.

Even when the number of marked winners is **constant** and every
unmarked label **always wins**, this task contains ordinary matroid
optimisation. In the examples below the budget is necessarily tight.
The difficulty comes from requiring a single contraction valid for
all interleavings left open by the unmarked comparisons.

## One copy per key

Given any matroid M on u labels, replace each i by a series pair
aᵢ, xᵢ. Mark xᵢ and impose just aᵢ < xᵢ. For any set S the rank is

    number of pairs met by S + r_M({i : both copies belong to S}).

The first copy of a pair adds one. The second has the original marginal
on completed pairs. These marginals are zero or one and can only
decrease under inclusion, proving the rank axioms even for original
loops. Every aᵢ wins and precisely r(M) marks win in any extension.

Take any shield of rank at most r(M). After contraction all marks
lose. All u unmarked labels must win to reach the total rank u+r(M).
Thus W contains no unmarked label. Write W = {xᵢ : i ∈ B}. Its rank
is |B|. For i outside B, the shield condition says exactly

    i ∈ cl_M({j ∈ B : aⱼ precedes aᵢ in Q}).

Indeed the pair i is met by aᵢ and adding xᵢ completes it. The
displayed set comprises the other completed pairs. In particular i
loses in original greedy on the actual a-order. Thus B contains the
entire original optimum and the budget forces equality.

Conversely run any exact comparison solver for M on the a-keys. On
its final transcript every consistent order returns the same B.
Put just the known predecessors of aᵢ before it, for any i outside B.
Greedy on that prefix takes exactly the B labels there, and they
span i. This proves the displayed condition. Contract their marked
copies for all of B. **The two tasks have identical comparison
complexity**, including for always-correct randomised algorithms.
The output B concerns the order of the a-keys. It need not describe
the actual winners among the x-keys.

[SeriesShield.lean](../../LinearMatroid/SeriesShield.lean) constructs the
rank, proves that tight shields contain only marked copies and decodes
every occurrence in a compatible greedy scan (theorem `reduction`).
The converse and comparison-tree arguments above are written proofs.

## A graphic version with many marks

Take a root and one spoke aᵢ to each vertex i. For every nonempty
requested subset S of the vertices, create a fresh vertex v_S with
marked edges to each i in S. Require only that each such edge
follow the spoke at its endpoint i. Distinct requests may overlap.

Every spoke wins because its endpoint is isolated when it arrives.
Exactly one edge wins per request. The budget is the number g of
requests. As before W contains no spoke. It must touch each v_S to
connect it after all spokes are added. Consequently W contains
exactly one incident edge per v_S. Indeed these g edges form a
forest of stars, and a second edge at any request would join two
different stars and exceed the budget.

If W attaches v_S to j, suppressing the edge to any other i in S
requires that aⱼ be known cheaper than aᵢ. The available spokes
include aᵢ, and the only way from j out of its star is aⱼ. Conversely
these comparisons suffice. So this shielding problem is **exactly
offline subset minima**. See [sparse maxima](../batches/SPARSE_MAXIMA.md).

Request every pair. A shield determines the full order, costing
Ω(u log u) comparisons even in worst-case expectation by the usual
uniform-permutation decision-tree bound. Here g is quadratic in u.
This is a lower bound in the number of **unmarked keys**, far below
linear in the whole graph size. Moreover, the unmarked part of the
original optimum is known without a single comparison. A method
which only needs those memberships can entirely avoid this cost.
