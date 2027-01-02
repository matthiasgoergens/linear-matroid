# Overlapping certificates suffice

[Local cuts](MASS_CUT.md) reduce the required preparation to finding one group at a time, charging comparisons to its size.

Suppose we know many small groups in which only a few labels can win.
A group comes with its own matroid explaining which labels can be
discarded. A single label can occur in many different explanations.
We can now use all of them fractionally, even when there is **no**
equally good explanation on their union.

## A sufficient condition for arbitrary matroids

Minimise with a strict weight order. On a matroid supplied as two
disjoint bases of size r, spend expected O(r) comparisons. Choose the
given orientation or the reversed dual after seeing the comparisons.
In this common orientation give a finite family of matroids Qⱼ on
subsets Xⱼ and nonnegative weights wⱼ. Require on every run

* safety, meaning each global winner in Xⱼ also wins in Qⱼ for
  every total order extending the transcript,
* load at most one, meaning Σ_{j:i∈Xⱼ} wⱼ ≤ 1 for every label i.

Write x = Σ wⱼ |Xⱼ| and k = Σ wⱼ rank(Qⱼ). If on every input order

    E x = r,       E k ≤ .2915 r,

then exact Las Vegas optimisation for arbitrary matroids takes
expected O(n) comparisons. **Finding such a preparation is open.**
All unweighted work is free. A single pool can use the more generous
[.299 bound](SEED_POOL.md). Below we separate the two tests.

In fact we need just three expected score guarantees for ax−k,
possibly using different preparations. Put d=.2915.

* At a=.29154 obtain at least δr for some absolute δ>0.
* At each of the two prices u defined below obtain at least (u−d)r.

For fixed transcript, price and direction this is a finite packing
LP. We can take rational optimal weights, even if the preparation
suggests real ones. Its dual gives another formulation. Assign each
label a mass yᵢ between zero and a, subject to

    Σ_{i∈X} yᵢ ≤ rank(Q)    for every safe Q on every X.

The maximum total mass is 2ar minus the best packing score.
Indeed the usual covering variables are a−yᵢ. They can be capped
at a because restricting any safe pool to the other labels preserves
safety by diminishing returns and cannot increase rank. Thus a
preparation can target the maximum feasible mass directly.

## Rounding without duplicate decisions

Inside one interval let z ≤ 1 denote the load of a particular
label. For 0 < τ ≤ 1 perform 128 independent rounds. In each round
select each offer j independently with probability τwⱼ/128.
Ignore empty offers. Give each covered label to its first selected
offer and restrict each selected matroid to its assigned labels.
Safety survives, and the resulting direct sum is safe since the
parts are disjoint. Its expected rank is at most τk. Expected size
is at most τx by the union bound and at least sx where

    t₀ = τ/128,   l = t₀−t₀²/2,   s ≤ 1−(1−l)^128.

Indeed in a single round the miss probability is at most
1−t₀z+(t₀z)²/2 ≤ 1−lz by the first two inclusion-exclusion terms.
The 128th power of 1−lz lies below the chord joining its endpoint
values on [0,1]. This gives coverage at least sz. All coins here
can be eliminated by maximising the required linear score over
assignments when only that score matters.

## The two experiments

Use [union rates](UNION_RATES.md#how-to-spend-the-charge) with

    b = 2.0080043, first multiplier t = 1.0391041,
    w = .7113684, γ = .3678038,
    second multipliers .9051468, 1.07, 1.12, 1.17, t, 1.2760922.

| Probability | c | e | s |
| --- | ---: | ---: | ---: |
| 1−w | 2.0971192 | 1.1006048 | .3912 |
| w | 2.1196365 | 1.3826693 | .3072 |

In each row set τ=(c−e)/b, h=bds and u=(e+h)/(c+e).
Both τ are below .5. The smaller coefficient h reflects the cost
of trimming overlapping groups. Rank is charged in full.

Apply [shared padding as in the single-pool argument](SEED_POOL.md#the-inner-experiment)
to the m-label sample with T≥4/ε pairs and ε=10⁻⁹. Split **each**
offer into successive interval minors, keeping its weight on each
piece. Ranks telescope and loads stay bounded. The common orientation
leaves T primal and T dual intervals. Let x,y denote weighted primal
and dual sizes divided by T, and U,V the corresponding weighted ranks
on that scale. As before a comparison cap with overflow probability
at most ε and discarding the padding give

    E[U+V] ≤ dm + u E[x+y−m] + 10εm.

Pick one uniform dual interval. Round its offers as above, run one
child certificate on the direct sum and contract the certified sample
winners. If its gain guarantee on size n and rank j is b(dn−j)−Ln
with 0 ≤ L ≤ bd, the expected saving on the exact sample bill is
at least

    E[h y − (c−e)V] − τ L m.

This uses the lower size bound for bd and the upper one for L.
In particular the child never needs separate credit for a label
appearing twice.

Write Aᵢ,Bᵢ for mean primal and dual loads across the T intervals
of each kind. Both are at most one. With updated posterior sample
winner probability Yᵢ', safety gives

    cU + eV + hy ≥ Σ [Aᵢ cYᵢ' + Bᵢ (e(1−Yᵢ')+h)]
                 ≥ Σ min(cYᵢ', e(1−Yᵢ')+h) + cu(x+y−m).

Subtract c(U+V) and average. The size term cancels. This is exactly
the [two-line estimate](POOL_FEEDBACK.md#4-a-price-for-overlap)
with the new h. The finite minimax score uses hy−(c−e)V. This term
is bounded in absolute value by m and uses no posterior information.

The chord argument still applies since .41<u<.45, h<c and the
slope of the chord from (z,cz) to (1,h) for z≤u lies in [−e,c].
The [exact checker](../../tools/check_fractional_rates.py) verifies
the rounding coefficients and the same two-experiment inequality
on the grid of denominator 150 augmented by rate clipping points.
It passes h separately into the [grid calculation](../../tools/check_union_rates.py).
The interpolation coefficient is still below 7. After subtracting
7/(4·150²) the margin exceeds .00056.

For clarity the [transfer to actual experiments](UNION_RATES.md#using-the-estimate-on-real-experiments)
has ample room. The budget error costs at most 22ε per label,
posterior replay at most (c+e)ε, the chord at most 2cε and bounded
insertions at most 3ε. Forecast and rate replacement costs at most
40ε using c<2.2, b<2.1, e<1.4, G≤2 and the same charge Lipschitz
bounds. Keep .0004 after finite rounding and minimax. Starting
with L=bd and halving the inherited deficit each level, depth 16
leaves gain at least b(dn−j)+.0003n ≥ b(.29154n−j).

## Closing the recursion

Use shared padding on the entire input of size n at a=.29154.
Take T large enough that removing 8n padding labels costs at most
δTn/2. One of the 2T real intervals has fractional score at least
δn/4. In this interval use a single independent draw per offer
with probability ρwⱼ, where ρ=min(1,δ/(4a)). Trim as above.
The expected integral score is at least

    ρ(ax−k) − aρ²x/2 ≥ ρδn/8,

using x≤n. The certificate on this direct sum gives positive linear
expected gain in the chosen direction. Recurse on the exact requests
and the residual as in [pool feedback](POOL_FEEDBACK.md#6-removing-the-prior-and-closing-both-recursions).
Expected total child volume shrinks by a fixed fraction, so summing
over generations gives the asserted comparison bound.

## A transcript that needs the extra freedom

Use the [binary parallel-pair construction](GRAPH_POOLS.md#what-a-graph-asks-of-the-auxiliary-matroid)
with t copies each of the complements of cycles of lengths seven
and nine. Thus r=16t. Reversing and dualising just exchanges sources
and targets. In a component of length 2m+1, use all cyclic translates
of a maximum clique of size m, each with weight 1/m and rank one
on its targets. Every target has load one. The fractional cost per
pair of components is 7/3+9/4=55/12 < .2915·16.

In contrast at any price 1/3<a<1/2 the best single safe score per
pair is 14a−4. Indeed sources and their own targets contribute at
most 2a−1 per source by the [arbitrary pool formula](GRAPH_POOLS.md#letting-the-algorithm-change-the-pool).
Among the remaining targets rank one covers at most m. Rank two
covers exactly 2m at best, by splitting a path into alternating
classes. It cannot cover the odd cycle because the two neighbours
of every vertex would have to be parallel, forcing all vertices
parallel. Rank three or higher gains at most one further label.
Thus omitting one target in each component is optimal.

Both inner prices in the **single-pool** test exceed .393, so
14a−4 < 16(a−.299) there. Even randomising the choice of pool
or direction cannot pass those tests on this transcript. This is
a separation for fixed information. Comparing the private pairs
directly solves these matroids in r comparisons.

[Lean](../../LinearMatroid/FractionalPools.lean) verifies the
single-round miss bounds, repeated-round chord and budget cancellation
over rationals. The probability model, reduction and separation are
written proofs. The finite numerical certificate is checked in Python.
