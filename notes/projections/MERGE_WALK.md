# How far does the running answer move?

[Omitting swaps](MERGE_BARRIER.md) can require sorting even when one proposal needs no movement. [Price buckets](PRICE_BUCKETS.md) remove the graph-size charge for shared shortcuts with few distinct disabled prices.

[Correcting a whole menu](EXCHANGE_SCREEN.md) gives an exact rank test for freezing every label untouched by a failed prediction.

[One shortest augmentation](AUGMENT_MERGE.md) handles a one-unit proposal in one parallel batch. [Finding the first k wrong predictions](../batches/FIRST_ERRORS.md) skips arbitrarily long runs of confirmations.

Suppose the incoming proposals C₀,…,Cₘ form a walk of length

    T = Σᵢ |Cᵢ − Cᵢ₋₁|.

All are rank-sized. They may be genuine bases or
[virtual bases](VIRTUAL_MERGE.md) when presented. They can be chosen
adaptively. Start D₀ = C₀ and merge each new proposal with the running
answer, preserving previous guarantees. At step i we can allow any
additive tolerance tᵢ ≥ 0 against Cᵢ. Work in the ideal extension of
the current matroid and lift to an actual basis only at the end.

**Theorem.** Without increasing any step's optimal virtual preparation
distance, we can ensure

    Σᵢ |Dᵢ − Dᵢ₋₁| + |Dₘ − Cₘ| ≤ T.                           (1)

Furthermore fix **any one order** π compatible with the final
transcript. Let Lᵢ(π) be the upward count in the
[clamping scan](VIRTUAL_MERGE.md#one-order-formula) with reference
Dᵢ₋₁, proposal Cᵢ and tolerance tᵢ. Simultaneously for all such orders,

    Σᵢ Lᵢ(π) ≤ T.                                              (2)

This bounds the sum on a common order. The individual preparations
cost Σᵢ max_{π compatible before step i} Lᵢ(π). We have not justified
exchanging that sum and maximum. The argument below identifies exactly
which comparisons still need paying for.

## Choose the nearest tie

Write D,C,t for one step. Of the virtual bases E satisfying
E(I) ≥ C(I)−t for every public ideal I, minimise |E−D|, breaking ties
by minimising |E−C|. Here E(I) counts members in I. Then

    D ∩ C ⊆ E ⊆ D ∪ C.                                        (3)

The second minimisation matters. We prove this with an exchange lemma
for the region between the two bounds

    C(I)−t ≤ E(I) ≤ r(I).

**Any** differing label can move towards C by one feasible exchange
also moving its partner towards C. This statement is relative to C,
without asserting that the feasible sets form a matroid.

Call an ideal upper tight or lower tight if the respective bound is
met. Each family is closed under intersection and union by submodularity
of rank and modularity of counts. Empty and full are upper tight.

* To add x in C−E let A be the smallest upper tight ideal containing
  x and B the largest lower tight ideal avoiding x, using the empty
  set if none exists. We have C(A−B) ≤ E(A−B). Indeed subtract the
  tight lower count on B from the lower bound on A ∪ B. In the
  fallback case use C(A) ≤ r(A) = E(A). Thus A−B contains some y
  in E−C. Replace y by x. Every upper tight ideal containing x also
  contains y. Every lower tight ideal containing y also contains x.
* To drop x in E−C take the smallest lower tight ideal A containing x,
  using the full set if there is none, and the largest upper tight
  ideal B avoiding x. Now C(A−B) ≥ E(A−B) by subtracting the lower
  inequality on A ∩ B from equality on A. In the fallback case use
  equal total sizes and C(B) ≤ E(B). Add any y in (C−E) ∩ (A−B)
  while dropping x. Again neither tight family can be violated.

Every other constraint has at least one unit of slack. If a member
of D ∩ C is missing, prescribe that addition. If an element outside
D ∪ C is present, prescribe that removal. Neither move increases
distance to D and both strictly improve distance to C. This proves (3).

## Every actual replacement pays for itself

[Merge D and E](PRICE_MERGE.md) by symmetric exchanges. Each pair
has one label in D−C and one in C−D by (3). If the newcomer wins,
the running answer changes both bits toward C. If the incumbent wins,
it stays put on both. Thus for each label separately, the new running
bit is either its old value or the current proposed bit.

The number of flips in that running bit plus its terminal disagreement
is at most the number of flips in the corresponding proposed bit.
Indeed a proposal flip increases disagreement by at most one, and
a running flip consumes one disagreement. Sum over the labels and
divide by two to obtain (1). The same proof allows arbitrary initial
D₀ by adding |D₀−C₀| to the right.

For (2), on every prefix of π the actual Dᵢ is between the required
lower count and rank. Its surplus over Dᵢ₋₁ is therefore a feasible
scan path. Its upward steps count exactly the replacements. Now use
single-order optimality and (1). The final lift is excluded from both
sums. It needs no comparisons.

## What is still expensive?

All comparisons won by newcomers together cost at most T. Every
remaining comparison is won by the incumbent. In particular, under
any prior and for any p > 0, the expected number of comparisons where
the newcomer has conditional winning probability at least p is at
most E[T]/p. Condition just before each question and sum the winning
indicators. The unresolved cost is concentrated on confirmations of
likely outcomes.

For a fixed walk with deterministic tie breaking, we can verify a
proposed history D₁,…,Dₘ in expected O(n) comparisons, independently
of its replay length. At each simulated comparison the winning endpoint
must belong to that step's final Dᵢ and the other must be absent.
This follows because compared endpoints are never touched again at
that step. Reject malformed histories or inconsistent simulated
transcripts, and check each simulated output equals the supplied one.
All of this is unweighted. Collect the claimed inequalities a < b
from the whole simulation. For each a test that it is the minimum
of itself and all its claimed successors. These are at most n set
minima on n labels, so [batched extrema](../../THEORY.md#verification-and-sampling)
give the stated bound. Success forces exactly the simulated run by
induction, and the true history always passes.

For example the hypothesis that the incumbent never changes can be
tested in one such batch. Verification does not find a good history
when that test fails. A single step can still have full rank cost
[even on a graph](MERGE_DISTANCE.md#one-change-can-cost-the-full-rank).
What we need is a way to batch confirmations **while discovering**
the replacements, or an alternative to the sequential walk.

## Checks

[MergeWalk.lean](../../LinearMatroid/MergeWalk.lean) proves the two
partner lemmas from the tight-family hypotheses and the amortisation
for each bit. The specialisation to virtual bases, comparison replay
and probabilistic arguments are written proofs. The
[small-instance check](../../scripts/check_virtual_merge.py) tests (3)
for every lexicographic minimiser in the 70,826 virtual merge cases.
