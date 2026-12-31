# Two sampling tests from chains of nearly tight cyclic flats

[Layer walks](LAYER_WALK.md) replace repeated global error charges by a sum over slices and give an exact minimum formula for missed target copies.

We can drop both the middle slack floor and the small-set nullity
assumptions of [local overload](LOCAL_OVERLOAD.md) under a different
condition. Even the **actual** cheapest rank-sized prefix can have
linear nullity. The sample can differ substantially from uniform
selection and still predict the right winners.

Two ideas matter. First, the same integer height controls the effect
of every sampling coin on a worst violated set. Second, to keep a
fragment small, intersect independent sets of neutral labels. A first
moment bound per pilot suffices, with no independence between labels.

## One slice

Take a g-label matroid with strict cheap-first order, minimum basis G
and integer reservations p summing to q bases, 0 < pᵢ < q. Write

    D(U) = q r(U) − p(U).

A cyclic flat is a closed set with no coloops in its restriction.
Let h(δ) count the most members in a strict inclusion chain of cyclic
flats with D(U) ≤ 2qδg. Count both endpoints if present. This is
a property of the unweighted slice with its reservations.

Release labels independently with probability δ. Freeze exterior
counts at p and let c be greedy in the q-copy union on the sample S.
For each i the vote is the sign of cᵢ−pᵢ with i forced into S.
As in [two pilots](UNBOUNDED_UNIFORM.md#2-predict-the-effect-of-releasing-each-label-alone),
these votes are obtained from one sample solution and shared extrema.

Here are two estimates. The first is phrased for δg ≥ 1.

* The expected number of neutral votes is at most

      (h(δ) + g exp(−δg/3)) / δ.                                (1)

* Give any list of t pairs (P,C) with P a true prefix and C any
  subset. Let u be the number of winners outside the union of P−C
  over this list. Write

      B = Σ [r(C) + |P−C| − r(P)],     L = Σ D(C).

  Predict membership by positive vote. The expected number of
  wrong bits is at most

      2q(u + B) + 2(1−δ)L/δ
        + O(qt [h(δ) √(g/δ) + g exp(−δg/3)]).                   (2)

The pairs are analysis witnesses. They need never be found. A useful
choice covers different runs of winners by different rank constraints.
The single pair (first r(X) labels, empty) costs B equal to the
nullity of that prefix and u equal to the same number. Here X is the
entire slice. More pairs can avoid both costs.

## Why a sampled neutral consumes a step of a chain

Every sampled prefix is the trace of a c-tight set, by the
[tight trace argument](BLOCK_ATOMS.md). Equivalently no later
sampled donor can transfer a unit to an earlier sampled recipient.
The witnesses can be chosen nested by taking successive unions.
For each one take its closure, then remove the coloops of the
restriction. The resulting cyclic flats are still nested and tight.

Indeed closing adds only zero-count labels by feasibility. Removing
a coloop removes exactly q units by the same argument on the
remainder. Removing all coloops leaves a flat, since none of them
is spanned by the remainder. The core operation is monotone because
a circuit remains a circuit inside a larger restriction.

A sampled label with count strictly between zero and q therefore
survives in the core after it enters the prefix and cannot be added
by closure before it enters. This forces a strict change. Every tight
core U has D(U) = c(U)−p(U) ≤ q|S|. On |S| ≤ 2δg there are at
most h(δ) sampled partial counts. Otherwise use g and the binomial
tail bound. A neutral sampled label is partial. Divide by δ because
each vote with its own coin forced is independent of that coin.
This proves (1).

## Recombining the true basis with the forecast

Set yᵢ = q 1_{i ∈ G} on S and pᵢ elsewhere. Its total can be wrong.
Let W be the maximum of y(U)−q r(U) over all U. We claim

    𝔼 W ≤ q h(δ) √(δg) + 2qg exp(−δg/3).                       (3)

This uses the [common potential argument](../adaptive-tests/FORCED_DEMAND.md#which-coin-can-change-the-overload)
with a signed change of orientation and a height restricted to
nearly tight flats.

Take the greatest maximizing set under inclusion. It exists by
supermodularity and is flat since y is nonnegative. Its cyclic core
K still maximizes, since a removed coloop costs q in rank units
and at most q in y. Increasing any coordinate of y can only enlarge
the greatest maximizer, by uncrossing the old and new maxima. Thus K
is monotone too. Since 𝔼 y is feasible,

    W ≤ Σᵢ (yᵢ − 𝔼 yᵢ) 1_{i ∈ K}.

Orient independent bits bᵢ so that yᵢ increases with bᵢ. Use the
inclusion coin on winners and its complement on losers. Let πᵢ be
its mean and aᵢ the increase, at most q. Let J be the maximum number
of eligible cyclic flats in a chain contained in K, where eligible
means D ≤ 2qδg. Then 0 ≤ J ≤ h(δ) and J is monotone.

Hold all other coins fixed. Write Δ for the change from bᵢ = 0 to
bᵢ = 1. If i enters K and the upper setting has |S| ≤ 2δg, then
ΔJ ≥ 1. Indeed the new K has D(K) ≤ q|S| by W ≥ 0, so append it
to any old longest chain. Even if the old K is ineligible this works.
Consequently

    aᵢ Δ1_{i ∈ K} ≤ q ΔJ + q 1_{upper setting oversized}.

Multiply by πᵢ(1−πᵢ) and average. For any function f of the coins
the expectation of πᵢ(1−πᵢ)Δf equals 𝔼[(bᵢ−πᵢ)f]. The exceptional
term costs at most q Pr[|S| > 2δg] per label, since the multiplier
is at most πᵢ. Summing gives the covariance of J with q Σ bᵢ plus
the exceptions. Cauchy–Schwarz and Var(Σ bᵢ) = gδ(1−δ) give (3).

## From feasibility error to actual greedy decisions

Low W alone does not force the right order. To exploit it, contract
the reserved exterior clones and inspect a prefix P of the sample
inherited from the full order. Among the desired sampled clones
from G in P, at most W are lost in rank. This follows from the
union rank formula applied to all y clones, since nullity cannot
increase on taking a subset and the exterior is independent.
Greedy therefore satisfies

    c(P ∩ S) ≥ q |G ∩ P ∩ S| − W.

For any C we also have c(C ∩ S) ≤ q r(C) − p(C−S). The mass
missing from full bundles in (P−C) ∩ S is bounded by

    q |(P−C) ∩ S| + q r(C) − p(C−S) − q |G ∩ P ∩ S| + W.

Take expectations. Since |G ∩ P| = r(P), the result is

    δq [r(C) + |P−C| − r(P)] + (1−δ)D(C) + 𝔼 W.

Sum over the list, charging uncovered sampled winners at most δqu
in expectation. Double counting only increases the bound. Expected
total c mass on S equals δp(X) = δq|G|, so expected mass on sampled
losers equals expected missing mass on sampled winners. Each wrong
sampled vote costs at least one such unit. Double the missing mass
bound and divide by δ for inclusion conditioning. This proves (2).

## Consequence for unknown blocks

Use the [mixed description and decoder](WEIGHTED_GAP.md) with its
F, q and defect budget h₀ (called h there). Keep the small-slice
decision tree condition. On strict blocks use the following conditions
in place of both large-block tests.

1. For g > F³ require witnesses for (2) at δ = 1/F whose bounds
   sum to O(n/F). For example it suffices to have t and h(1/F)
   bounded, Σ(u+B) = O(n/F) and Σ L = O(n/F²).
2. For g > F⁷ require h(F⁻⁵) = O(F).

Then exact optimisation takes expected O(n + F³⁰⁰ h₀) comparisons.
Only one detail of the decoder changes. Run 310 independent sparse
pilots and keep a label only when neutral in **all** of them and
its public feasible forecast is interior.

Indeed (1) at rate F⁻⁵ gives expected neutral set size O(F⁶) in
each such strict block. By Markov the probability it exceeds F⁷/2
is O(1/F). For the intersection to exceed that threshold, every
pilot must do so. Independence across pilots gives O(F⁻³¹⁰).
Charge the entire block on failure. This calculation is for the
ideal local responses on the fixed order. The actual intersection
differs on at most the sum of all sign errors and forecast mismatches,
still O(F⁵ h₀) in expectation. Original quota blocks retain the
one-pilot gap bound. Blocks of size at most F⁴ are hit with
probability at most 310/F, which suffices. All subsequent releases
use fresh coins, and the decoder requires only the size bounds and
survival of intact small blocks. The constant number of pilots
preserves the claimed comparison bound. The same amplification
applies to any other proof of an O(F⁶) first moment per large block.

## A large middle violation that no longer matters

Use g = 4m labels, rank 2m, and one extra cap of m+1 on the first
2m labels A, with m ≥ 2. Take p identically one, q = 2. The rank
is the minimum of size, 2m, and m+1 plus the number outside A.
This gives strict interior slack on all proper nonempty sets.
The only cyclic flats are empty, A and X. Visit A before its
complement. The first 2m labels have nullity m−1.

Take the prefix of length m+1 with C empty, then the prefix of
length 3m−1 with C = A. They cover every winner, B = 0 and L = 2.
Thus the dense error is O(√(Fg) + F), within O(g/F) for g > F³.
The sparse height is at most three.

In contrast, uniform filling of the sample puts min(2|S ∩ A|, |S|)
units on sampled members of A. Adding the frozen members gives
excess min(|S ∩ A|, |S−A|) − 2 on A. Its expectation is at least
2mδ − O(√(mδ)) − 2. Thus for b < 2m this single middle cut can
break both budgets in [the previous approach](MIDDLE_CUTS.md).
The example is itself nested. Its point is that accurate votes and
accurate uniform releases are genuinely different requirements.

[Lean](../../LinearMatroid/CyclicPilot.lean) checks monotonicity of
the cyclic core, the two partial-bundle inequalities, coin bias and
prefix loss arithmetic. The covariance, sampling and reconstruction
proofs here are written arguments. It remains open how to bound the
effective height or replace the witness list on general hard priors.
