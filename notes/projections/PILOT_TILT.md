# Put the height inside the square root

[Sampling both sides](SLOT_PILOT.md) gives an order-independent height bound for matroids with a basis filling all cyclic flats and for their minors.

The charge for a chain of changing constraints can be reduced from
h√(δm) to O(√(hδm)). The algorithm uses the original independent
coins. In the analysis, raise their probabilities together over a
short interval. The total number of sensitive changes along this
path matters, even when a long chain is possible on other inputs.

This improves two bounds. In [layer walks](LAYER_WALK.md) one can
use a single cyclic height for the entire matroid, allowing the
height to grow almost linearly. In [forced demand](../adaptive-tests/FORCED_DEMAND.md)
the additive comparison cost becomes linear in the number of
changes of a vector of local tables.

## A sampling lemma

Let m independent bits Xᵢ have probabilities πᵢ in {δ,1−δ},
0 < δ ≤ 1/2. Consider a finite maximum

    W(X) = max_z [d(z) + Σᵢ aᵢ (Xᵢ−πᵢ) Rᵢ(z)],

where 0 ≤ aᵢ ≤ a and 0 ≤ Rᵢ(z) ≤ s. Write Rᵢ(X) for the response
at a chosen maximizer. Suppose increasing bit i never decreases
its own response. This follows by adding the two optimality
inequalities when aᵢ > 0. Ignore zero coefficients.

Use independent uniform numbers to couple Y(u) at probabilities
πᵢ+u, for 0 ≤ u ≤ w ≤ δ. When bit i switches on this path, record
only the change of its **own** response. Let D(w) be the expected
sum of those changes. Then for every w > 0 in this range,

    𝔼 W(X) ≤ max d + a [smw/2 + 2δ D(w)/w].                      (1)

Suppose a common monotone integer potential of range h increases
strictly at every positive own response change. Then D(w) ≤ sh,
so

    𝔼 W(X) ≤ max d + 3as √(δmh).                                (2)

One can also take h to be any upper bound on D(w)/s at the
chosen width. In particular a bound in expectation along random
paths suffices. At h = 0 use D(δ) = 0 and let w tend to zero.

**Proof.** All candidate objectives are nondecreasing, so
W(X) ≤ W(Y(u)) pathwise, keeping the original centring π.
At a fixed u set bᵢ = πᵢ+u. Condition on all other bits and let
Δᵢ be the change from setting i to zero versus one, with sign
chosen as response at one minus response at zero. Then

    𝔼[(Yᵢ−πᵢ)Rᵢ(Y) | others]
      = u 𝔼[Rᵢ(Y) | others] + bᵢ(1−bᵢ) Δᵢ
      ≤ us + 2δ Δᵢ.

Integrate over u and divide by w. The integral of Σ 𝔼 Δᵢ is
exactly D(w). Indeed bit i switches at its uniform number minus
πᵢ, with density one on this interval, independently of all other
switch times. Simultaneous switches have probability zero. This
proves (1). Each positive change costs at most s and consumes one
unit of potential. For 0 < h ≤ δm take w = √(δh/m). For h > δm,
use the original bits directly and bound each centred contribution
in expectation by asδ via its positive part. This proves (2).

[Lean](../../LinearMatroid/PilotTilt.lean) checks the conditional
identity and inequality after clearing denominators, and the
pathwise bound for arbitrary lists of switches. The expectation
and integration argument is written. The shared shift is only a
proof device. It may depend on the unknown answer.

## Sampled matroid counts

Use the [layer walk notation](LAYER_WALK.md#expected-error-and-the-algorithm).
On layer X put m = |X|. The cost is the maximum of

    y(Z) − q r_X(Z),       Z ⊆ X,

where sampled entries are q on targets and zero on nontargets,
and frozen entries are pᵢ. Orient the coins upward, using inclusion
for targets and absence for nontargets. The coefficients aᵢ are
q−pᵢ or pᵢ. The response is membership in the cyclic core of the
greatest maximizer, as in [cyclic pilots](CYCLIC_PILOT.md).
It is a maximizer also under every tilted law, since the possible
vectors y have not changed. The core is monotone, and its longest
chain height in the cyclic flats grows when a label enters.
Count strict inclusions, so its range is at most h_X.

Apply (2) with a = q and s = 1. The maximum mean term is bounded
by the old reservation and target charges. Thus in the vote error
bound (3) of layer walks one may replace C by

    3 Σ_X √(h_X |X|) ≤ 3 √(n h_M),                               (3)

where h_M is the cyclic height of the whole matroid.

To verify the last inequality, the heights of successive slices
sum to at most h_M. In each slice choose a longest chain of cyclic
flats. For a member Z lift it by adjoining all previous layers,
taking closure in M and removing restriction coloops. The lifts
are nested, even between layers. Their traces on the current layer
are exactly Z. Closure adds no other label of the layer by flatness
in the contraction. Each z in Z is spanned by Z−z in the slice,
so is spanned by the earlier layers together with Z−z in M and
survives removal of coloops. Thus every strict local step gives a
distinct strict global step. Now apply Cauchy–Schwarz.

In detail, let p be a sum of q bases with every entry strictly
between zero and q, with q fixed. Fix any target T and ordered
partition in which every cheaper nontarget is in a strictly
earlier layer than every dearer target. Let G be greedy. Write

    A = Σ_X max_{Z ⊆ X} [p(Z) − q r_X(Z)],
    B = Σ_X [|T ∩ X| − r_X(T ∩ X)].

At δ = 1/F for F = (1+log* n) ⌈log₂(2(1+log* n))⌉², n ≥ 2,
the same sample, forced votes and exact sparse repair take expected

    O_q(n + F |T △ G| + F² A + F B + F^(3/2) √(n h_M))           (4)

comparisons on the given order. The algorithm never needs T or the
partition. In particular h_M = O(n/F³), A = O(n/F²) and
B + |T △ G| = O(n/F) suffice for expected linear comparisons.
One can use the sharper sum in (3) where preferable. Only this
last sum is used if one replaces h_X by a bound on the expected
number of own entries on the local tilted path.

### The square root is sharp for this pilot

Take h disjoint copies of the rank-k uniform matroid on 2k labels,
n = 2kh. Order all winners before all losers, take T = G and use
one layer with q = 2 and p all ones. Then A = B = 0, and the
cyclic height is exactly h. The cyclic flats are precisely unions
of whole summands. The old single-layer bound required
h = O(√n/F^(3/2)) for linearity by that estimate alone. The new
threshold is O(n/F³).

In each copy let X and Y count sampled winners and losers.
They are independent binomials with parameters k and δ. The
available mass on sampled labels is X+Y. The actual missing
target mass is exactly (X−Y)⁺. Thus even the one-step walk through
the full layer gives the exact missing mass by maximizing over
unions of copies. There is no further gain from adapting the walk
to this sample.

For kδ ≥ 1 the variance σ² of X−Y is 2kδ(1−δ) ≥ 1. The fourth
moment is at most 3σ⁴+σ² by expanding the sum of independent
centred bounded terms. Interpolation of the first and fourth
moments gives 𝔼|X−Y| ≥ σ³/√(3σ⁴+σ²) ≥ σ/2. By symmetry and
Cauchy–Schwarz the expected missing mass summed over the copies
is Θ(√(δnh)). Even the positive-vote error is Θ(√(nh/δ)).
Each sampled winner missing one or two units is predicted wrong,
and excess counts on losers have the same expectation. Divide
by δ for the forced votes.

This is a limitation of this one pilot and its decoder. The
matroid itself admits deterministic linear selection, and it
does not give a comparison lower bound.

## Bounded private groups sharing arbitrary resources

Use the [forced demand model and notation](../adaptive-tests/FORCED_DEMAND.md).
There are m blocks of size at most s. A block is retained with
probability 1/q, q ≥ 2, and scaled by q. The sum Z of layer
overloads in that note is a single maximum over tuples of layer
choices. For a fixed tuple z its value before maximization is

    d(z) + Σ_B q (X_B − 1/q) R_B(z),

where d(z) ≤ 0 by feasibility of the true winners and tightness
on the witness chain. Here R_B is the sum of the increments of
trapped demand on the chosen initial parts of the layers. It lies
in [0,s] by telescoping. Greatest layer maximizers are monotone
in the coins. As proved in the linked note, the number of positive
own changes on any increasing path is at most t, the maximum number
of strict changes of the entire vector of local tables along one
increasing hidden chain. We can therefore use D(w) ≤ st directly.

Apply (2) with δ = 1/q and a = q. For v live labels and m ≤ v,
the old signed correction and forced-majority decoder give

    𝔼 Z ≤ 3s √(qmt),
    𝔼 absolute sampled count error ≤ 2 𝔼 Z,
    𝔼 wrong live bits ≤ 4 𝔼 Z ≤ 12s √(qvt).

The live blocks may include contracted dummies as in the original
minor construction. For t > 0 and integer d ≥ 8 choose

    q = min(P, max(1, floor(v/(144s² t d⁴)))),

where L = ⌈H log₂(2H)⌉, H = 1 + log* n, P = L ⌈log₂(2L)⌉.
For q = 1 use the exact solve, so the error is zero. Otherwise
the expected bit error is at most v/d². The one-step cost
O_s(v + vP/q) is O_s(v + t P d⁴), including the q = 1 case.
If t = 0 the visible tables are independent of the hidden bits
and the blocks can be solved separately.

The [repair recursion](../adaptive-tests/PILOT_THRESHOLD.md#3-adjust-density-on-the-successive-minors)
uses at most four children and expected child volume at most 4v/d.
The vector-change bound survives passing to minors. Stop at depth
⌈log_{d/4} L⌉ and use the general solver on the remaining labels.
This gives exact expected comparison cost on every order

    O_s(n + t P d⁴ 4^⌈log_{d/4} L⌉).                             (5)

The previous bound used t² here. Taking d = 4·2^⌈√log₂(2L)⌉
gives expected linear comparisons for t ≤ n/L^(1+η) for any fixed
η > 0, independently of the number of hidden bits.

The two applications use different heights. A chain of cyclic flats
in M need not describe changes of the local tables of a presentation.
Neither bound supplies a cheap presentation or compatible flag for
arbitrary matroids. The tilted path estimate offers another question
even at large worst-case height. How often does a coordinate entering
the path change **its own** maximizing response?
