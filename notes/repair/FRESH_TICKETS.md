# Choose both follow-up samples after solving the first one

[Replaying the ticketed outcome](TICKET_REPLAY.md) raises the sufficient
error rate to 17.4% by recomputing affected side decisions.

In [thinned repair](THINNED_SQUARE.md) we passed a random third of
the predictable labels of a solved sample to the two follow-up
problems. We can instead **offer tickets to labels that were never
sampled, including labels blocked by the original sample**. The two
follow-ups can start from different samples with the same answer.

The first sample can now have **any law**, including a deterministic
choice based on earlier comparisons. The bound is conditional on
its realised answer. We can optimise the ticket pool to within any
fixed additive εn in expected linear comparisons. This works even
when the conflict graph is too dense to list cheaply. For the old
independent pilot the new score recovers the [filter-after-thinning
bound](../sampling/MIXED_FIBRES.md#filter-after-thinning) in expectation
and can improve it by a linear amount.

## A score for an arbitrary solved pilot

Fix a strict cheap-first order on n labels, an arbitrary predicted
mask B and a pilot sample S of size s. The rows are B, outsiders
are its complement X. Contract unsampled rows, delete unsampled
outsiders and request the free greedy basis on S. Charge s for
this request. Write J for the sampled labels disagreeing with B.

Use the [mixed fibre theorem](../sampling/MIXED_FIBRES.md#the-fibre-theorem).
It gives forced absences F and an optional bipartite graph H on L.
Precisely the samples J ∪ Z for independent Z in H have surprises J.
The two shores of H are rows and outsiders, since the completed
answer A = B △ J agrees with B on L. Write j = |J| and f = |F|.
Admission is unweighted and F can be found by batched extrema
against J.

Choose **any** Q ⊆ L, based even on additional comparisons. For
each v in L let d_Q(v) count its neighbours in Q and set

    C(Q) = Σ_v [1 − (8/9)^d_Q(v)],
    score(Q) = 27j − 9s − 9f + 3|Q| − 9 C(Q).

There is a repair round of total requested volume P including the
pilot, leaving m labels and fixing h prediction errors, with

    9 E P + 4 E m − 32 E h ≤ 4n − score(Q).                 (1)

All expectations here are over fresh coins after choosing Q. The
algorithm need not know the score to get this bound.

## Two different starts

Draw T ⊆ Q by independent rate-1/9 coins. Call these labels ticketed.
Write W = J ∩ X and U = J ∩ B.

* Start from J ∪ (T ∩ X). Release all remaining rows. This gives
  the first side problem on B ∪ W ∪ (T ∩ X), with no contractions.
* Start from J ∪ (T ∩ B). Restore all remaining outsiders. The second
  side problem has all X free and just U ∪ (T ∩ B) free among rows.
  Contract the remaining rows.

Both starting answers are already known by the fibre theorem, since
each uses just one optional shore. **J ∪ T itself can fail.** On a
parallel pair with the wrong prediction and empty pilot, either
singleton has no surprises, while their union has two.

Apply the [ordinary side filters](SQUARE_REPAIR.md#four-corners)
separately. In the first problem W wins by release. Pay for ticketed
outsiders and for rows passing the reversed dual test. These rows
are precisely the rows of J ∪ F ∪ N_H(T ∩ X), by the
[neighbourhood identity](../sampling/MIXED_FIBRES.md#the-two-filters-are-neighbourhood-queries).
In the second problem U loses by restoration. Pay for ticketed rows
and outsiders of J ∪ F ∪ N_H(T ∩ B). Thus

    P ≤ s + j + f + |T| + |N_H(T)|,
    E P ≤ s + j + f + |Q|/9 + C(Q).

A ticket may also be charged as a neighbour in the other problem.
There is no disjointness assumption between T and its neighbourhood.

## Why the final filter still works

Use the same final filters as in [the original round](THINNED_SQUARE.md#filtering-with-a-biased-sample).
Let V be their combined survivor set. The h losing rows of the first
problem and winning outsiders of the second, counted together, are
global errors in V. Thus m = |V| − h. The opposite count z of first
problem outsider winners plus second problem free row losers satisfies
z ≤ h by the same rank inequality. It needs no common starting sample.

All W and U contribute to z. The only remaining contributions are
ticketed labels passing their final test. For every x in Q the test
uses only strictly cheaper predecessors in the relevant orientation,
so it ignores x's own ticket. Consequently

    z = j + |T ∩ V|,       E|V| ≤ n − |Q| + 9(E z − j).

Substitute in the bill to get (1). No probability argument involves
the original pilot coins.

## Optimise the pool in expected linear comparisons

For every fixed ε > 0 we can attain expected score within εn of
the maximum over all Q. We use [near-minimum bipartite cover](../certificates/PIVOT_DESCENT.md).
The optimisation has its own random coins, independent of the real
tickets.

Make K trials. In each, independently keep each **directed potential
incidence** u → v with probability 1/9. A retained incidence counts
only if the underlying comparison is an edge of H. Let c(Q) count
the pairs (v,trial) hit from Q. Then E c(Q) = K C(Q).
The directed coins are independent even for edges sharing a source.
Hence for fixed Q this is a sum of K|L| independent indicators.
Using a single random ticket per source in this simulation would
invalidate that independence.

For any fixed η in (0,1), Hoeffding and a union bound give

    Pr[any Q has |c(Q)/K − C(Q)| > ηn] ≤ 2^(n+1) exp(−2Kη²n).

Take K a sufficiently large constant so this is at most η for n ≥ 1.
Each deviation is at most n even on failure. Thus the expected
maximum absolute deviation is at most 2ηn.

Use a bipartite cover on sources u and targets (v,trial), with an
edge for each retained active incidence. Give sources cost K and
targets cost 3. For uncovered sources Q the cheapest completion costs

    K(|L| − |Q|) + 3 c(Q).

This minimises exactly the negative empirical score up to scaling
and an additive constant. Replace each vertex by as many copies as
its integral cost, and each possible edge by the corresponding
complete bipartite graph. A cover must take a whole endpoint group
on every active edge, so partial groups can be discarded. The two
directions of the original graph give separate components. Reverse
comparisons in one component to use the same proposal convention.
Copies share keys and every comparison can be simulated on the
original labels. For fixed K the graph has O(n) vertices.

A (1+η) expected approximation to cover costs at most ηKn above
optimum since taking all sources suffices. This loses at most 3ηn
in empirical score. Passing between empirical and true scores twice
costs at most another 36ηn in expectation. Choose 39η ≤ ε.
The true tickets are drawn only after this optimisation.

## Comparison with thinning inside the pilot

For the rate-1/3 pilot write S = J ∪ Z and D = J ∪ F ∪ N_H(Z).
Take Q₀ = E − D, including the selected optional vertices. This pool
recovers the old expected score **conditional on J**. To check one
direction, hold the opposite shore of Z fixed. By the
[conditional sampling law](../sampling/MIXED_FIBRES.md#the-two-filters-are-neighbourhood-queries)
the remaining shore consists of independent rate-1/3 draws on that
shore of Q₀. Thinning again at rate 1/3 is exactly a fresh rate-1/9
draw there. The two shores need not have the same joint law, since
their neighbourhood costs add.

Let g count neighbours lost by ordinary thinning. Thus conditional
on J we have E C(Q₀) = E[|D| − j − f − g]. Substitution gives

    E score(Q₀) = E[3n − 9s + 36j − 12|D| + 9g].

Averaging over J leaves 9 E g since E s = n/3 and E|D| = 3 E j.
The optimised rule gains in addition the expected gap between the
best pool and Q₀, up to εn.

For example take independent parallel pairs, predicting the dearer
label in each. On one pair J is empty with probability 8/9. Given
this event, H is an edge and Z is a singleton with probability 1/2.
Each offered vertex contributes 3−9/9 = 2, so offering both instead
of Q₀ gains one unit on average conditional on empty J. Otherwise
there are no optional vertices. This gives a gain of 8/9 per pair
over the old score. Scores add over the direct sum. This is a gain
in the proved bill, not a lower bound on the old algorithm's cost.

## A sufficient condition for general optimisation

On every input let an expected-linear preparation choose B and S.
The pilot itself is charged as a recursive solve. Let k be the
number of prediction errors. If for a fixed γ > 0 one has

    E[32k − max_Q score(Q)] ≤ (5−γ)n,

then exact optimisation uses expected linear comparisons. Take
ε ≤ γ/2. After just **one** new round run ordinary thinned repair
with the inherited mask on the residual. Its expected requests cost
at most (4m+32(k−h))/9 by [telescoping](THINNED_SQUARE.md#why-it-terminates).
Together with (1) the expected total child volume is at most
(1−γ/18)n. Local expected comparisons are linear since m,k ≤ n.
Use fresh preparation inside every requested solve. Geometric
summation by generation with mathematical answers gives finite
expected total size and almost sure termination.

This condition permits a sample chosen after inspecting comparisons.
We have not established the required preparation on arbitrary
matroids. The comparison above concerns the ordinary independent
pilot. It does not subsume the [signed policy](SIGNED_SQUARE.md)
or add the earlier victim savings automatically.

## Verification

[Lean](../../LinearMatroid/FreshTickets.lean) proves one-shore reuse
from the fibre theorem, the own-coin span identity, and the arithmetic
for the round, benchmark, cover and recursion. The probabilistic
assembly and optimisation are written proofs.
[Exhaustive checks](../../scripts/check_fresh_tickets.py) cover 1,279,288
weighted cases on uniform, loop/parallel, Fano and Vámos examples.
They test separate starting answers, both side fixings, final
certificates, the conditional inequality and the benchmark identity.
