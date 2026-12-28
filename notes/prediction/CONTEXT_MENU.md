# Testing many block partitions with one sorted sample

The [random cut reduction](CROSS_CONTEXT.md) needs a basis and a
partition into blocks. Call these together a plan. Its cost K is
the mean number of exchanges made by optimising the rows on one
side of a fair block cut against outsiders on the other side.
**We can choose the plan adaptively from a large menu without
solving the individual cut problems.** In particular we need no
bound on the number of cuts or on the largest block for this test.

Fix the actual order of n labels. Let L plans be given, let K₀
be their minimum cost and put ℓ = ⌈log₂ n⌉. For n ≥ 2, if

    ln L + K₀ ln(en/K₀) = O(n/ℓ),                              (1)

then in expected linear comparisons we can return a plan of expected
cost at most εn for any fixed ε > 0. Use zero for the second term
when K₀ = 0. Thus a menu of exp(O(n/log n)) plans may contain just
one good plan. The optimum basis itself need not be on any list.

**Sufficient condition for the original question.** Construct such a
menu on every matroid in expected linear comparisons, with local solves
for the selected plan taking expected linear comparisons in total.
Then apply this test with ε = 1/4096 and the random cut recursion.
Use fresh coins for the cut solves. The menu can depend on earlier
comparisons. We have no general construction satisfying (1).

## Why keeping every cut matters

A plan with many bad cuts might also have some free ones. Indeed both
monochromatic cuts are always free. A flat list of (plan,cut,guess)
triples lets the easy cuts gain probability as hypotheses are rejected.
That would evaluate a different objective. Instead, every time we
evaluate a plan we give each of its cuts exactly its original weight.

Here is a more general bound. Write πᵢ for the initial probability
of plan i. For every cut c of i use a distribution wᵢ꜀ on guesses D
for the optimal basis Fᵢ꜀ in the cut minor. We use free labels only,
omitting the common contracted set. The centre Bᵢ꜀ consists of the
free rows. Write d(U,V) = |U − V| for equal-sized sets. Assume
positive rational weights, and define

    h = minᵢ [ ln(1/πᵢ) + E_c ln(1/wᵢ꜀(Fᵢ꜀)) ].

The expectation is uniform within plan i. For p,τ in (0,1] and
positive integer T, the algorithm returns a plan I, and for any
fresh uniform cut of I it can also return a tentative answer D.
It uses

    E comparisons ≤ p n ℓ + T + h/τ,
    E d(D,F_Ic) ≤ (2/p) [nτ + (1+n/T)h + ln 2].                (2)

The same statement holds for arbitrary collections of matroids on
subsets of the common ground set indexed by (i,c). All counts are
weight comparisons. The unweighted bookkeeping can be exponential.

## The test

Include each label in A independently with probability p and sort A
once. Keep a separate live list of guesses for every plan and cut,
initially all its bases. Write mᵢ꜀ for the live fraction of the initial
local probability mass. Start plan weights Wᵢ = πᵢ. Repeat T rounds.

1. Save the distribution Q that chooses a plan proportionally to W,
   a cut uniformly in that plan and a guess from its live local prior
   normalised by mᵢ꜀. Draw one uniform label x independently.
2. Use the [sampled exchange threshold](THRESHOLD_LIST.md) of every
   triple at x. This is the dearest sampled member of D exchangeable
   with outsider x. Use a dummy below all weights if there is none,
   including when x is inactive or inside D.
3. In decreasing threshold order, form the shortest remaining prefix
   of Q-mass at least τ. Compare x to its last threshold. If x is
   cheaper, mark that prefix and repeat on the suffix. Keep the
   **original** masses throughout the round. Stop on a failed test,
   a dummy or remaining mass below τ.
4. Remove the marked guesses in their respective cuts. If sᵢ꜀ is
   the fraction of that cut's previously live mass retained, first
   multiply Wᵢ by E_c sᵢ꜀. Then cap Wᵢ at πᵢ times the geometric
   mean of the **new** mᵢ꜀ rounded up to a power of two.

Return a sample from a uniformly chosen saved distribution. The
plan can be sampled first and the local guesses drawn on demand.
All thresholds use the same sorted A. Step 4 needs only rational
arithmetic since the dyadic bound can be checked by raising both
sides to the number of cuts.

## Two roles for the weight bound

No actual optimum is removed. Write gᵢ for the geometric mean of
the current mᵢ꜀. At every snapshot

    πᵢ gᵢ ≤ Wᵢ ≤ 2πᵢ gᵢ.

Indeed gᵢ is multiplied by the geometric mean of sᵢ꜀, at most the
arithmetic mean used in the first update. The cap preserves the lower
bound and gives the upper bound. In particular the total weight Z
stays at least exp(−h), since mᵢ꜀ ≥ wᵢ꜀(Fᵢ꜀).

**Probe cost.** If the round marks mass R, total weight falls to at
most (1−R)Z. Thus ∑ R ≤ h and at most h/τ successful probes occur.
At most one further comparison is needed per round. The starting mass
whose threshold beats x is at most R+τ by the shortest-prefix rule.
Let v count the labels violating a triple's tests. Uniform x and
averaging the saved distributions give

    E v ≤ nτ + nh/T.                                            (3)

**Selection bias.** Let Q₀ be the initial triple distribution. For
each saved distribution Q, its relative entropy satisfies

    D(Q || Q₀) = ∑ᵢ (Wᵢ/Z) ln(Wᵢ/(Z πᵢ gᵢ)) ≤ h + ln 2.

This follows by averaging ln(1/mᵢ꜀) over the still uniform cuts.
For any score f on triples, Jensen on exp(f) Q₀/Q gives

    E_Q f ≤ D(Q || Q₀) + ln E_Q₀ exp(f).

Use f = p d(D,Fᵢ꜀)/2 − v. For each fixed triple, the [witness
lemma](THRESHOLD_LIST.md#the-thresholds) gives E_A exp(f) ≤ 1.
Average over A and apply Jensen to the logarithm. Together with
(3) this proves (2), including the dependence of Q on the sample.

## From guessing answers to choosing a plan

Use πᵢ = 1/L. Within each cut give every basis D at distance j
from its centre unnormalised weight

    4^(−j) / binom(n,2j).

There are at most binom(n,2j) such bases by symmetric difference,
and the centre has weight one. Thus the normaliser is between 1
and 4/3. Evaluating at the plan attaining K₀ and using concavity,

    h ≤ ln L + ln(4/3) + 2 K₀ ln(en/K₀).

Here j ln 4 + 2j ln(en/(2j)) = 2j ln(en/j). Also the expectation
of exp(p j/2) under each initial local prior is less than two by a
geometric series. Use the same score argument with

    f = p d(Bᵢ꜀,Fᵢ꜀)/2 − v.

By the triangle inequality its exponential moment is at most two
under the initial prior and sample. Since the cut stays uniform,
this directly bounds the desired cost

    E K_I ≤ (2/p) [nτ + (1+n/T)h + ln 4].                       (4)

Take T = n, τ = 1/ℓ and p = C/ℓ for a sufficiently large constant C
depending on ε and (1). For ℓ < C sort and evaluate the plans exactly.
This proves the claim. The cost K of the chosen plan is an expectation
on a fresh cut, even though all the tests shared one sample.

This criterion does allow large answer entropy. For example take
independent parallel pairs with fair orientations, one row per pair,
and keep each pair in one block. The one plan has K = 0, while the
global optimum has n/2 bits of entropy. The test is unnecessary on
that example. Its purpose is to combine local optimisation with
uncertainty about the correct decomposition.

## Checks

[Lean](../../LinearMatroid/ContextMenu.lean) proves the rational AM-GM
inequality on full binary trees of cuts and both sides of the
rounded update after clearing roots. The [threshold file](../../LinearMatroid/ThresholdList.lean)
proves the rank and sampling lemmas. The relative entropy calculation
and algorithm composition are written proofs.
[The test](../../scripts/check_context_menu.py) enumerates all cut answers on small
binary inputs and checks survival, scan coverage, the cap, the
weight decrease and the probe budget. Its extra check max k(c) ≤ 4K
follows by thinning the rows of a fixed cut by fair block coins,
then its outsiders independently. Retained losing rows survive as
losses under additional contractions, and retained winning outsiders
survive under deletion. Adding the other available rows and outsiders
can only increase the number of exchanges by these same monotonicities.
