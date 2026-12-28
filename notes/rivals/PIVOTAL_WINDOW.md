# One round of real comparisons with guaranteed progress

[The cutoff sweep](WINDOW_SWEEP.md) charges every known comparison
simultaneously, with arbitrary offsets. It gives a lower bound on
information learned about the real basis using the cost of coupling
its full law to independent uniforms.

Use the [threshold graph](PIVOTAL_GRAPH.md) with shifts p. Compare
m disjoint pairs with qᵢⱼ ≥ τ. Let P be any resulting transcript,
and let K(P) consist of all greedy bases attainable by strict orders
extending P. Set

    V(P) = E min_{G ∈ K(P)} ∑_{i ∈ G} Sᵢ

using fresh independent synthetic priorities Sᵢ uniform on
[−pᵢ,1−pᵢ]. The minimum can choose a different compatible order for
every draw. Fix h = τ/4. For **every** outcome of the comparisons,

    V(P) − V(empty) ≥ m² h⁶ / (16n).

Thus when independent rounding loses linear rank, one nonadaptive
linear-size round buys a linear increase in this bounded potential.
For two supplied complementary bases the shifts can all be 1/2,
so the comparisons depend only on the unweighted matroid.

## Finding simultaneous contradictions

Draw a single additional t uniformly in [−1,1], independent of the
synthetic priorities. Call the labels before t the prefix C and
those in [t,t+h] the window W. Ignore ties, which have probability
zero. Write each observed comparison as y cheaper than x. Count the
pair if

1. x and y both lie in W, with x synthetically cheaper than y,
2. after contracting C they are nonloop parallel elements, and
3. they remain nonloops after also contracting W minus the two.

The third condition is important. We want many simultaneous
contradictions that cannot all be repaired by one outside change.

Each pair is counted with probability at least h³/2. To see this,
first expose all other priorities. Integrate over t for which the
whole window fits inside both priority ranges. Condition 2 tested
on the other labels has expected integral at least qₓᵧ−h by the
pivotal formula, trimming only the upper end of the common range.
If condition 2 holds and condition 3 fails, the other labels go
from not spanning x to spanning it during the window. For each
fixed draw this can happen on a set of starting times of length
at most h. The remaining expected integral is at least qₓᵧ−2h.
The two fresh priorities meet condition 1 with probability h²/2
there. The density of t is 1/2, giving the claim.

## Why k counted pairs cost at least k exchanges

Let B be the synthetic optimum. In the window minor M/C restricted
to W, each counted pair is a separate rank-one component. It has
rank one and removing it lowers rank by one. Greedy takes x from
every counted pair.

Fix **all outside statuses** to agree with B, leaving only the 2k
counted labels free. The resulting minor is exactly the direct sum
of the k parallel pairs. Indeed B inside C spans C. The other
window winners span the remaining window components after C.
The later winners are independent over C ∪ W, so contracting them
does not change any ranks on the pairs after these contractions.

Now use any one real order extending P with answer G. Impose the
outside statuses one at a time, always running greedy in this same
real order on the remaining face and lifting fixed decisions.
Each step either leaves the answer alone or makes a single exchange
that corrects a disagreement with B. For a forced winner, contract
it, which can only remove other winners by the span test. For a
forced loser, delete it, which can only admit other winners. The
fixed rank of the lifted basis gives the single exchange in each
case. Feasibility is witnessed by B. Hence distance to B never
increases. At the end the real order takes y in every pair, giving

    |B − G| ≥ k.

This holds simultaneously for every compatible G. In particular it
holds for the best compatible basis under the synthetic priorities.
Its expected distance is at least mh³/2. Apply the [margin
inequality](PROBE_STABILITY.md#1-paying-for-changed-winners) with
density one, reversing signs and translating scores as necessary.
The proof there only uses unit density and the single-exchange
margins, so the different unit intervals are harmless.

## Why individual feasibility tests fail

In the binary column representation with columns numbered from zero,

    columns = [15, 10, 13, 6, 14, 5, 7]
    C = {1}, W = {0,2,4,5,6}, B = {0,1,2,4}, G = {0,2,3,4}

the window pairs are (0,5) and (2,6). Neither 0→5 nor 2→6 is
a feasible exchange at G, yet both cross exchanges 0→6 and 2→5
are feasible. An order giving G must put 0 before 6 and 2 before
5. Asking for 5 before 0 and 6 before 2 creates a cycle. Testing
the two direct exchanges alone would miss the contradiction.

## The recursion gap

[Caching through a recursion](PIVOTAL_TREE.md) pays for asking all
the frequent-pair questions at every node of an ordered split tree.

The increase is measured **from the empty transcript**. It need
not repeat after conditioning. The compatible bases need not form
a matroid. Even if one passes to the ordinary matroids on the
[remaining swap components](../exchanges/SWAP_COMPONENTS.md), forgetting the
internal comparisons can give back the gain. A sufficient next
step would be to preserve a constant fraction of this gain when
forming the next ordinary subproblems, with a separate rule for
small independent rounding loss.

[Lean](../../LinearMatroid/PivotalGraph.lean) checks the window probability
arithmetic, distance step and final cost calculation. The structural
and probabilistic reasoning above is a written proof.
[Exhaustive checks](../../scripts/check_pivotal_window.py) range over prefix and
window sets, synthetic bases tight there, and possible real bases.
For any proposed reversal of more pairs than the basis distance,
they check for a cycle among the proposed comparisons and the
real basis's exchange constraints.
