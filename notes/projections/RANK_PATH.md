# When random contractions must expose the same winners

[Adaptive probes](PACKET_PROBE.md) — Hidden price windows can pay for the rank saving even when packet ranks grow.

[Choosing a basis of packets](GREEDY_CONTRACTION.md) allows a matroid constraint on which packets are contracted and gives a rank test with prescribed fractional marginals.

Take a basis B, shuffle it and release its elements one at a time
from contraction. Each release exposes one more member of the true
optimum W. How much can this permutation of W depend on the shuffle?

**Dichotomy.** Substantial variation pays for a rank decrease with
just one projected solve. On the hardest priors for a divergent gap
in the [rank-sensitive bound](../repair/RANK_LIST.md), the permutation
instead has an approximately deterministic prefix at **every** size,
simultaneously. This holds even for a shuffle of packets chosen after
cheap comparisons. The reference order can depend on the hidden
weights. Computing it cheaply remains open.

This extends [two independent releases](RELEASE_OVERLAP.md) by changing
the recursion and allowing independent choices of whole subsets.
We count comparisons on ordinary matroids, minimise with a public
tie break and allow unlimited structural work.

## One draw, many releases

In a call on n elements of rank r > 0, retain a random quarter A
(independent coins), of rank s. Write W for the optimum **on A**.
Fix the weights, A and any preparation transcript. Draw independent
random sets Xᵢ in A, with arbitrary finite laws. Their possible
supports may overlap. Allow a fixed extra set X₀. Put

    C = X₀ ∪ ⋃ᵢ Xᵢ,        Dᵢ = X₀ ∪ ⋃ⱼ≠ᵢ Xⱼ,
    F(C) = greedy winners in A/C, excluding the contractions.

Each winner passes the greedy rank test against its cheaper
predecessors together with C. Shrinking C can only keep such a test
successful. Thus F(C) ⊆ F(Dᵢ) ⊆ W. Define

    ℓᵢ = |F(Dᵢ) − F(C)| = rank(C) − rank(Dᵢ),
    Z  = ⋃ᵢ (F(Dᵢ) − F(C)),      Q = Σᵢ ℓᵢ².

We have Σᵢ ℓᵢ ≤ rank(C). Indeed any basis of C has at least ℓᵢ
elements in C − Dᵢ and those portions are disjoint. In particular,
rank at most b per random contribution gives Q ≤ br.

1. Recurse on A/C to obtain F(C).
2. Extend F(C) structurally to a basis of each A/Dᵢ. Each prediction
   misses at most ℓᵢ winners. [Batch correction](../batches/BATCH_CORRECTION.md)
   on the common keys computes all these answers for expected
   O(n log₂(2 + Q/n)) comparisons. Rows of zero loss need no work.
3. Contract F(C) ∪ Z in **A**, forgetting C. Recurse for the rest of
   W. This works because every forced element belongs to W.
4. Expand W by the [quarter filter](../repair/RANK_LIST.md#first-sample-then-choose-a-reference)
   and solve the resulting restriction with the ordinary solver.
   This costs expected O(n + Lr) for a common ordinary rate L ≥ 1.

The two recursive ranks sum to **s − |Z|**, since the second has
rank rank(C) − |Z|. Their ground sizes sum to at most 2|A|.
Only distinct new winners earn savings.

## A sufficient condition that does not name any winners

Draw C' independently from the same conditional law. Then

    Δ = E |F(C) △ F(C')|,             Δ² ≤ 4 E|Z| E rank(C).       (1)

For each e apply the [one-sided product inequality](../sampling/GROUP_VICTIMS.md#a-one-sided-inequality-for-arbitrary-product-spaces)
to the indicator of **absence** from F(C). Write hₑ for the sum over
coordinates of the conditional chances that redrawing just that
coordinate changes absence to presence. Every such redraw retains
Dᵢ, so e must occur in F(Dᵢ) − F(C). Pointwise,

    #{e : hₑ > 0} ≤ |Z|,           Σₑ hₑ ≤ Σᵢ ℓᵢ ≤ rank(C).

Half of Δ is the sum of the indicator variances, hence at most
E Σₑ √hₑ. Cauchy over labels and draws proves (1). Another Cauchy
allows averaging Δ over the actual input, quarter and preparation,
always comparing two draws on the **same** input and transcript.
The algorithm never computes the second draw.

Consequently expected O(n + Lr) exact optimisation follows if on
each minor we can prepare these laws at that cost, with expected
batch cost also O(n + Lr), and

    r − E s + E Δ ≥ α r

for any fixed α in (0,1]. Indeed expected rank decreases by at least
α²r/4 by (1), and expected child size is at most n/2. Sum both
geometric bounds over generations. The batch budget allows, for
example, b ≤ (n/r) 2^(Lr/n). This is a conditional rank-sensitive
result. It does not construct the required laws for all matroids.

## Why use whole packets?

Within A take a direct sum of r/b uniform blocks of rank b, each
with b expensive basis rows and at least b cheaper alternatives.
Contract a subset of the rows. Each block exposes the cheapest
alternative prefix of length equal to the number of released rows.

For **any** independent row biases the two lengths in a block
differ in expectation by at most √(b/2), by variance. Moreover all
single releases together nominate at most one extra winner per
block. With a fair coin for the entire block, Δ = r/2 and
E|Z| = r/2. Even this full release bill is linear when n ≥ br.
This compares choices for the same fixed rows, without claiming
these easy matroids require sampling.

## A uniform conclusion along a path

Use the [record ratio and hardest prior](../repair/RANK_LIST.md#what-a-counterexample-to-the-rank-bound-must-hide)
A₀ = max D(M)/(n + Lr) through a size ceiling, where D is optimal
worst-order expected cost. For any one layer above with expected
preparation plus batch expense c, using exact ordinary minimax trees
at the two children gives

    A₀ [n/2 + L(r − E s + E|Z|)] ≤ c + O(n + Lr).

So if A₀ diverges, every experiment costing o(A₀(n + Lr)) has
E Δ = o(r), since n = o(Lr) on these records. The same is true
for any choice of parameter made from the preparation transcript.

Now let Cₜ decrease along a finite ordered grid. Assume each marginal
has the product-union form above and that selecting any one grid
point from the public data meets this expense condition uniformly.
Cross-time coupling is arbitrary subject to nesting. Write Fₜ = F(Cₜ).
There exists a permutation π of W, fixed given weights, quarter and
preparation **before** the random path, such that

    E maxₜ |Fₜ △ π[1..|Fₜ|]| = o(r).                              (2)

To see this, condition again on weights, quarter and preparation.
The majority sets Pₜ = {e : Pr[e ∈ Fₜ] ≥ 1/2} are nested subsets of
W. Order W by first entry, appending those never present. At each t,

    aₜ = E |Fₜ △ Pₜ| ≤ Δₜ,      | |Pₜ| − mₜ | ≤ aₜ,
    mₜ = E |Fₜ| = s − E rank(Cₜ).

The crucial point is that mₜ is computable **without the weights**
given the prepared law. For fixed K split [0,r] into K bins of
width r/K, breaking boundary ties consistently. Keep the first and
last time in each occupied bin. For t between such endpoints u,v,

    |Fₜ △ Pₜ| ≤ |Fᵤ △ Pᵤ| + |Fᵥ △ Pᵥ| + |Pᵥ − Pᵤ|
               ≤ |Fᵤ △ Pᵤ| + |Fᵥ △ Pᵥ| + r/K + aᵤ + aᵥ.

The first line follows by checking elements outside Pᵥ − Pᵤ.
Maximise and take expectations, bounding the endpoint errors by
their sum. A uniformly chosen endpoint has E Δ = o(r), so for
fixed K this gives r/K + o(r). Changing prefix size from |Pₜ| to
|Fₜ| costs at most another copy of the mismatch. Let K grow after
taking the limit. This proves (2).

For a random shuffle of packets partitioning B, give each packet
an independent uniform integer release time in 1..m, breaking ties
randomly. At each grid point packets still contracted are independent.
With m much larger than the squared packet count the chance of any
tie is o(1), costing o(r) in expected maximum error. Thus (2) covers
every packet boundary of a uniform shuffle. For singletons it covers
every prefix size. It says nothing about exact order inside short
windows, or about finding π with few comparisons.

[RankPath.lean](../../LinearMatroid/RankPath.lean) proves persistence,
redraw containment, the exact fresh-winner count and the packet sum
from the rank axioms. It also checks the interpolation inequality
and the factor two for matching prefix lengths. The probability
arguments, choice of grid and algorithmic assembly are written proofs.
