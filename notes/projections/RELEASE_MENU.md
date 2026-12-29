# Test exponentially many starting pairs with one pilot

[Screening projected ranks](RELEASE_SCREEN.md) chooses among many reference bases and hidden row sets before solving one release.

The [excess movement reduction](HALF_RELEASE.md) starts from two
bases B,C. Do we have to choose them before seeing any sample?

**Theorem.** Let ℓ = ⌈log₂(2n)⌉. Give a menu of L pairs of bases
with ln L ≤ Dn/ℓ, on an arbitrary n-label matroid. For pair j write

    bⱼ = |Bⱼ △ Cⱼ|,    Xⱼ(p) = Kⱼ(p)/p² − bⱼ/2,

where Kⱼ(p) is the mean number of units moved on a p-release. Fix
rational q in (0,1] and ε > 0. For sufficiently large n, if minⱼ Xⱼ(1/ℓ) ≤ n, we can choose J with

    E X_J(q) ≤ minⱼ Xⱼ(1/ℓ) + εn                 (1)

using expected O(n) comparisons. Constants can depend on D,q,ε.
The menu may be prepared adaptively before the pilot. The selected
pair is assessed on a **fresh independent** q-release. No individual
candidate needs an optimisation oracle. As usual, structural work
may be exponential.

For example it would suffice to construct such menus with minimum
excess at most 0.05n on every input. Choose q = 1/16 and ε = 0.01,
then [pay for one sample and square repair](HALF_RELEASE.md#paying-for-the-sample).
The missing step is the menu construction. A menu consisting of exact
guesses (B = C = G for some entry) already works by
[threshold lists](../prediction/THRESHOLD_LIST.md). Here no listed
basis need be close to G. On disjoint pairs, for example, the two
complementary bases can each miss half the winners and still have
zero excess.

## One local test controls simultaneous changes

Fix one entry and suppress its index. Let z be its starting counts,
F(S) the optimal counts after releasing S, and dᵢ(S) = |F(S)ᵢ−zᵢ|.
Thus 2k(S) = Σᵢ dᵢ(S). For any S ⊆ T we have

    Σ over i in S of dᵢ(T)
       ≤ 2k(S) + Σ over x in T−S of dₓ(S+x).                   (2)

Here is why the single-label changes suffice even though each can
move two copies. Work in the two-copy minor with counts outside T
fixed. For each x in T−S call its first zₓ copies rows and its
other copies challengers. Freezing x contracts its rows and deletes
its challengers. Copies use a consistent public order.

First keep every row contracted and allow all challengers. This can
only lose pilot winners. Each pilot winner still present wins in the
full T solve, since freeing rows shrinks its predecessor set. The
number lost equals the number of winning challengers by rank
conservation. Each winning challenger at x also wins when only x
is released beyond S, since deleting other challengers and freeing
the rows at x both shrink its predecessor set. These challengers
number at most the positive part of F(S+x)ₓ−zₓ.

Apply the same proof to the reversed dual to count new pilot winners
by the negative parts. Summing and using the triangle inequality
on the pilot proves (2). This reasoning charges actual moves even
when a label has two available copies and only one wins.

## A score with two interpretations

Take a pilot S at rate p, sort it once, and write t = p+(1−p)q.
Use the following score for each pair, with the same S for all.

    R(S) = 2k(S) + q Σ over x outside S of dₓ(S+x) + pt(n−b).

For a fixed pair, flipping the coin of x shows that its off-sample
contribution before multiplying by q has mean (1−p)/p times its
on-sample movement. Thus

    E R(S) = 2pt (X(p) + n/2).                                 (3)

We need a reverse inequality when the index J depends on the pilot,
its sorted order and arbitrary further comparisons. Draw an independent
q-sample V after selection and put T = S ∪ V. Conditional on T alone,
S is an independent p/t-thinning of T. Fix 0 < η < 1/4. For each
fixed j, conditional on T, the exponential moment at parameter η of

    Zⱼ = (1−η)(p/t) 2kⱼ(T) − Σ over i in S of dᵢⱼ(T)

is at most one. Indeed for a = dᵢⱼ(T) in [0,2] we have
1−exp(−ηa) ≥ ηa(1−η), and the factors multiply. So
E maxⱼ Zⱼ ≤ ln L / η by summing the moments and taking logarithms.
This step avoids conditioning the thinning on the selected index.

Use (2) for J. Conditional on the pilot and choice, each label
outside S joins T with probability q. Also kⱼ(T) ≥ kⱼ(V) pointwise
by the [refreezing inequality](HALF_RELEASE.md#why-this-is-an-excess).
Thus, setting a = (1−η)(q/t)² ≤ 1,

    a E[X_J(q) + n/2] ≤ (E R_J(S) + ln L / η)/(2pt).           (4)

The nonnegative shift pt(n−b) lets entries with different disagreement
sizes compete. In particular the proof never assumes the selected
entry has typical pilot movement.

## Finding a low score in linear comparisons

All pilot optima are free after sorting. For each off-sample x,
F(S+x)ₓ is nonincreasing in the slot of x among the pilot labels
by the greedy rank test on each copy. Therefore dₓ(S+x) is the
sum of at most four threshold bits, two for increases and two for
decreases. For each direction and unit, the entries whose bit is
one form a prefix in a known threshold order. Dummy thresholds
allow constant bits. One comparison tests a prefix endpoint.

Start with equal weights on entries. For n rounds save the current
normalised distribution, draw a uniform label x with replacement,
and use the per-entry loss

    [dₓ(S) + q [x outside S] dₓ(S+x) + pt [zₓ ≠ 1]] / 4.

Its conditional mean for entry j is Rⱼ(S)/(4n). The first and last
terms are free. To learn a threshold prefix approximately, start
from its front and test the first endpoint accumulating at least
τ = ηp mass. On success mark the entire chunk and continue on the
suffix. Stop on failure or on remaining mass below τ. In each of
the four orders the omitted positive mass is at most τ. Use the
same distribution for all four. Thus the estimated losses lⱼ
underestimate the true losses, with mean shortfall at most τ.
Multiply each weight by 1−ηlⱼ. At the end choose a uniform saved
round and draw J from its distribution.

For clarity, let A be the sum of the distribution means of estimated
losses over all rounds. The final total weight, starting from one,
is at most exp(−ηA). Each individual weight is at least
exp(−η Σ lⱼ/(1−η))/L by the logarithm inequality. Comparing with
any fixed j and averaging over the draws gives

    E R_J ≤ E Rⱼ/(1−η) + 4 ln L / η + 4nτ.                     (5)

Every successful threshold test records at least τ positive mass
with coefficient q/4. Hence the probe count is at most
4n + 4A/(qτ). For the best entry at rate 1/ℓ, (3) and monotonicity
of excess give E A = O(pn + ln L / η) for p ≥ 1/ℓ.

Take p = K/ℓ for a sufficiently large constant K. Equations (3)–(5)
give, with m = minⱼ Xⱼ(1/ℓ),

    E X_J(q) + n/2 ≤ [ (m+n/2)/(1−η)
                      + 5Dn/(2Kqη) + 2ηn/q ] / a.

Choose η small, then K large, then n large so t/q is close to one.
Since m ≤ n, this proves (1). Sorting and probing each cost expected
O(n) comparisons. For smaller sizes with q ≥ 1/ℓ we can sort everything
and choose the best entry at q. When q < 1/ℓ the comparison
between rates need not hold. In the optimisation application
sort these bounded instances directly. Rational parameters suffice throughout.

## A limit of the test

Proximity to G alone cannot replace the pilot condition in this
argument. Over the binary field use unit vectors a₁,…,aₘ, a label
v equal to their sum and labels xᵢ = a₁+aᵢ for i = 2,…,m.
Take the price order a₁,a₂,x₂,a₃,x₃,…,aₘ,xₘ,v.
Greedy takes all unit vectors. Use twice the same starting basis
B = {v,a₂,…,aₘ}, just one exchange away.

For 2 ≤ i < j ≤ m, xᵢ can replace aⱼ at B since its expansion
is v plus all unit vectors except a₁ and aᵢ. Thus if the pilot hits
any early xᵢ and any late aⱼ, at least one unit moves. The probability
tends to one at rate 1/ℓ, by using disjoint halves of the index range.
In contrast 2p times the number of global membership errors tends
to zero. Directly bounding pilot movement by the sampled fraction
of the global mistakes would be invalid. The older expansion of
[approximate lists](../prediction/THRESHOLD_LIST.md) is still useful.

## Verification

[Lean](../../LinearMatroid/ReleaseMenu.lean) proves the one-direction
pilot loss bound on occurrences under the rank equality, and the
pointwise triangle inequality. The dual application, probability
and learning arguments are written proofs. The
[finite check](../../scripts/check_half_release.py) tests both
directions on all 1,224,195 nested sample cases across the labelled
matroids of sizes one through five and all starting count vectors.
