# Learn on a smaller network and test against the original weights

[Threshold prediction](PILOT_THRESHOLD.md) gives exact expected linear comparisons with bounded blocks and up to n/L^(1+η) shared resource types for any fixed η > 0, with L = ⌈(1+log* n) log₂(2+2 log* n)⌉.

[Sampling capacity units](ATOM_PILOT.md) replaces the sum of
square roots of arc loads by the sum of square roots of vertex
throughputs on finite arcs.

[Scaling matroid unions](UNION_PILOT.md) gives expected O(n + P r/√d)
comparisons for the union of d copies of **any** matroid, with union
rank r, H = 1 + log* n and P = O(H log₂³(2H)). The bound also handles
mixtures, charging each winner according to its assigned type.

[Sampling whole blocks](BLOCK_PILOT.md) permits private competition
and an arbitrary shared submodular cost. It gives linear comparisons
with bounded blocks and O(n/(H³ log₂⁸(2H))) shared bits, H = 1 + log* n.
The repeated-key solver also handles polynomially many copies in H
at the same comparison rate per key as for a single occurrence.

Suppose there are n slots with arbitrary prices. Each job type j
needs c_j slots and specifies an arbitrary set of eligible slots.
The lists can overlap in any way. With h types and r = Σ c_j ≤ n,
we can find the cheapest feasible occupied set in expected

    O(n + P √(hr)) weight comparisons,
    H = 1 + log* n,   L = H log₂²(2H),   P = L (1 + log₂ L).

In particular **h ≤ n/P² suffices for linear comparisons**. One can
have rank n/2, dense arbitrary incidences and growing h simultaneously.
All bounds are on each fixed input, allowing free unweighted computation.
The more precise charge is P Σ √c_j. A few high multiplicities can
coexist with many singletons. The algorithm also works when all jobs
cannot run, optimising cardinality first.

The idea is to sample **slots** and scale **demands**. We can measure
how well the smaller instance predicts the full solution entirely
by analysing its errors *inside* the sample. No true prices, assignment
or even estimate of the number of errors is supplied to the algorithm.

## A sampling identity for any two matroids

Fix the target M, its greedy basis G in the true strict cheaper-first
order, and any proxy matroid N on the same labels. Use public tie
breaking. Include each label independently in S with probability p.
Solve N on S exactly, giving B. Predict a label x wins when

    x is outside the N-span of all cheaper sampled labels.

These predictions A cost expected O(n) comparisons given B. For
sampled labels use B membership. For an outsider use the
[batched fundamental circuit filter](../../THEORY.md#verification-and-sampling)
against B. The cheaper part of B spans every cheaper sampled label,
so we need only compare x to the maximum of its circuit mates. Handle
loops and labels outside the span directly. In particular, we never
sort B. The circuit maximum gives an individual threshold price.

For each x its own sample coin has no effect on its prediction. Thus

    p E|A △ G| = E|B △ (G ∩ S)|.                              (1)

This also holds separately for misses and false positives. The proxy
must be fixed independently of S, or one must check independence from
the tested coin separately. An adaptive choice after seeing S cannot
automatically use (1). The target on the right is the restriction of
the full *answer*, which may differ from optimising M on S.

## An exact algorithm using several sample sizes

Fix matroids M₀ = M, M₁, … on the original ground set before sampling.
Starting with S₀ = E take successive independent fair half samples
Sᵢ of Sᵢ₋₁. Write Bᵢ for the greedy answer of Mᵢ on Sᵢ and put

    eᵢ = E|Bᵢ △ (G ∩ Sᵢ)|.

Stop at depth d = ⌈log₂ max(2,n)⌉ and solve the last sample by sorting.
Its second moment in size is at most two. Work backwards. Given Bᵢ,
predict on Sᵢ₋₁ with the Mᵢ filter, then run [exact mask repair](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
on Mᵢ₋₁ restricted to Sᵢ₋₁ with fresh coins. Conditional on Sᵢ₋₁,
apply (1) with fixed target mask G ∩ Sᵢ₋₁. By the triangle inequality
the expected number of mistakes relative to Bᵢ₋₁ is at most

    2 eᵢ + eᵢ₋₁.

The intermediate answers are exact, even when the predictions are
poor. The expected sample sizes sum to at most 2n. Using the
[general solver](../general/FLOOD.md) at rate O(L) inside repair gives total

    O(n + P Σ_{i=1}^d eᵢ).                                    (2)

A useful feature is that every eᵢ can be bounded using the **same**
unknown optimal solution on the original instance. We do not have to
show that the smaller networks have routings as nice as the original.

## Directed networks

Each label starts at a specified vertex. An independent set can route
one unit from each selected start to a common sink, with integer arc
capacities and arbitrary uncapacitated arcs. Multiple labels may start
at one vertex. Write c_a for a finite capacity. Fix any routing of G
by simple paths and let f_a count its paths using a.

**Theorem.** The exact expected comparison bound is

    O(n + P Σ_{finite a} √f_a).                                (3)

Any routing works for the bound. We can minimise the sum over routings
of G in the analysis. For jobs, give each slot uncapacitated arcs to
all its eligible types and each type a single arc to the sink with its
demand as capacity. This proves the opening claim by Cauchy-Schwarz.
More generally h finite arcs and at most b such arcs per path give
O(n + P √(hbr)) for rank r.

**Stability.** Changing capacities from c to c' changes at most
2 Σ |c_a − c'_a| greedy bits, even on a restriction. Indeed by
integral max flow and min cut the rank on X is the minimum over
source sides U excluding the sink of

    |{x ∈ X : start(x) ∉ U}| + Σ_{a leaving U} c_a.

Replace infinite capacities by n+1 throughout. Each term is jointly
submodular in X and U, being a nonnegative directed cut term.
The resulting normalised monotone submodular rank has unit increments,
so defines a matroid. For one changed arc the difference of joint
tables is a signed multiple of the arc crossing indicator. Along
any increasing chain the indicator has at most one run of ones.
By [contraction of directed variation](PROJECTED_VARIATION.md#1-a-contraction-theorem)
gains and losses are each at most the absolute change. Sum over arcs.
For arcs entering the sink the indicator only rises and the factor
two can be dropped.

**Why scaling works.** At level i put p = 2^(-i). Use the public
capacities floor(p c_a) for Mᵢ, leaving uncapacitated arcs alone.
For analysis let X_a count the sampled paths of G using arc a. Consider
the hidden capacities obtained by clamping floor(p c_a) to the interval

    [X_a, X_a + c_a − f_a].

The lower endpoint admits all sampled winners. The upper endpoint
reserves space for all unsampled winning paths. Thus any feasible
sample routing under these capacities can be combined with the
original unsampled winning paths. The hidden greedy answer on Sᵢ
is exactly G ∩ Sᵢ. A larger answer would increase the original rank,
and a lexicographically better one would improve G after the same
unsampled winners are added to both sides.

For each finite arc X_a is binomial with parameters f_a and p.
Raising the public capacity to the lower endpoint costs at most
max(0, X_a − p f_a) + 1. Lowering it to the upper endpoint costs
at most max(0, p f_a − X_a), since p(c_a − f_a) ≤ c_a − f_a.
Thus when p f_a ≥ 1 the expected distance is at most
√(p f_a) + 1 by the variance bound. When p f_a < 1, we have
floor(p c_a) ≤ c_a − f_a, so only the lower endpoint can cost
anything, at most X_a. Hence the expected distance is at most
2√(p f_a) in all cases. No independence between arcs is required.
Stability now gives eᵢ ≤ 4 · 2^(-i/2) Σ √f_a. Sum the geometric
series in (2) to obtain (3).

## Why this alone cannot settle the general problem

Even a direct sum of n/2 private pairs defeats prediction by any
single fixed half-sample proxy. Orient each pair independently at
random, keeping the pair blocks in a fixed order. When a label's
mate is absent from the sample, the cheaper sample seen by that
label is identical in either orientation. Its target bit is fair.
Thus the expected full error is at least n/4, even for a random
proxy chosen independently of the order and sample. Some fixed
order attains at least this expectation. One comparison per pair
solves the original problem. A general solution needs to exploit
local comparisons or a richer predictor in such cases.

## Verification

[ScaledPilot.lean](../../LinearMatroid/ScaledPilot.lean) proves (1) for the
fair coin by summing over the entire sample cube for two rank oracles.
It also checks
the clamping inequalities for every integer denominator. The routing,
probabilistic estimates and total cost arguments are written proofs. Run
`python3 -B scripts/check_scaled_pilot.py` for exhaustive samples on 500 seeded
networks. The checker computes ranks by enumerating cuts, routes the
full greedy answer independently by path search, and tests the hidden
optimum, stability charge and per-label error identity.
