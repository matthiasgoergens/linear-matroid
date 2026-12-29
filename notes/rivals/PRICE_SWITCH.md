# When changing one price changes several winners

A [calibration of individual marginals](CALIBRATED_BRIDGE.md) can
point to the wrong rivals. Instead reproduce the **whole law of the
answer**. There is a cost. Changing a single synthetic price can
now displace several winners. How much of this is unavoidable?

Here is a reduction for any known distribution on strict orders of
the n labels of any matroid, n positive. Use minimum bases and bits.
After at most n/(2ε) expected real comparisons, at **each** posterior
of positive probability we get the following alternatives.

* The optimum membership bits are nearly independent in the sense
  that their total correlation is small compared with n.
* Resampling one uniformly chosen synthetic price changes many
  memberships in expectation.
* There are linearly many disjoint pairs that frequently change
  together in a bounded-size switch, yet almost never serve as
  symmetric exchange partners in that switch.

More precisely, prescribe any positive lower bound on total
correlation per label, any constant upper bound on the expected
number changed, and any fixed shortlist length. For sufficiently
small constant ε, under these two bounds the third conclusion holds
with positive constants independent of n. Even the **other**
exchange partners of the first label evade any such shortlist with
positive probability during the switch.

The prices are a way of coupling hypothetical answers. The algorithm
never sees the actual winners or any such switch. Neither a small
total correlation nor a frequent joint change currently supplies a
general solver.

## Spend comparisons on reversible exchanges

Let G be the optimum and μ its current law. For distinct i,j write

    uᵢⱼ = Pr[i ∈ G, j ∉ G, G−i+j is a basis].

While both uᵢⱼ and uⱼᵢ are at least ε for some pair, compare that
pair and update the posterior. On the two events the comparison is
forced in opposite directions. If q is the chance i precedes j,
averaging the relative entropy of the comparison conditional on G
against its unconditional law gives information at least

    uᵢⱼ log₂(1/q) + uⱼᵢ log₂(1/(1−q)) ≥ 2ε.

No comparison repeats. The chain rule and H(G) ≤ n give the bill,
even if we interleave additional tests charged separately.

At termination take **any coupling** B,B' of μ with itself. Call j
a partner for i if i and j switch sides in opposite directions and
swapping them is feasible in both bases. For each direction of i's
change, the partner event has probability at most min(uᵢⱼ,uⱼᵢ).
Thus for any list L fixed before the coupled draws,

    Pr[i changes with some partner in L] ≤ 2ε |L|.              (1)

When i changes it always has a partner. If B contains i and B'
does not, the fundamental circuit of i in B' must contain another
label outside the closure of B−i, since that closure excludes i.
This label works. The replacement need not have positive μ-mass.

On the hypothetical [hard priors](../prediction/OUTSIDE_ANSWER.md)
each individual comparison already gives O(1/R) bits. So (1) holds
there with ε = O(1/R) without any preparation. This trades a log
factor in the independent-draw estimate for arbitrary dependence.

## A coupling with an intrinsic test for independence

At a leaf draw independent standard normals Zᵢ. Use the
[whole-basis prices](BASIS_PRICE.md) with Gaussian costs, choosing

    B(Z) = argmin_{H in supp μ} [Σ_{i in H} Zᵢ − y_H]

to have law μ. To see existence maximise the expected minimum plus
Σ μ(H)y_H. Normalise max y = 0. The expected minimum is at most
zero by testing a maximally priced basis. The objective thus tends
to minus infinity if min y does, so continuity gives a maximiser.
Translation invariance gives an unrestricted maximum. Ties are null
and price difference quotients bounded by one, so the derivatives
μ(H) − Pr[B=H] vanish. Moreover this B minimises expected total
Gaussian cost over **all** couplings with μ, since the expected
price term is fixed.

Hold all but Zᵢ fixed. Let A and D be the best alternatives with
and without i, omitting Zᵢ from both scores. The residual score of
D minus that of A is a threshold tᵢ. Put

    fᵢ = Φ(tᵢ),    pᵢ = E fᵢ,    V = Σ Var fᵢ,
    Δ = Σ h₂(pᵢ) − H(G),

where Φ is the normal CDF and h₂ binary entropy. A missing side
means constant membership and zero variance. We have

    Δ/n ≤ h₂(√(V/n)),       V/n ≤ 2 √((ln 2) Δ/n).             (2)

Indeed the independent bits 1[Φ(Zᵢ) < pᵢ] differ from B in expected
Σ E|fᵢ−pᵢ| ≤ √(nV) positions. Encode the bits by B and the error
mask, using entropy subadditivity, concavity and V ≤ n/4.

Conversely write I(p) = φ(Φ⁻¹(p)) for normal density φ, extended
by zero at the ends. The expected negative cost of B is Σ E I(fᵢ)
by integrating each truncated normal. Generate the same law in
label order, including each label when Φ(Zᵢ) is below its conditional
membership probability qᵢ given the preceding bits. Optimality gives

    Σ [I(pᵢ) − E I(fᵢ)] ≤ Σ E [I(pᵢ) − I(qᵢ)].

The left side dominates V since I'' = −1/I ≤ −2. For the right,
|I'(p)| = |Φ⁻¹(p)| ≤ 1/√(p(1−p)) by the normal second moment
on the smaller tail. Thus |I(p)−I(q)| is at most twice the angle
between the unit vectors (√p,√(1−p)) and (√q,√(1−q)). Its cosine
is at least exp(−KL(q||p)/2) by Jensen applied to the square root
likelihood ratio under q, using nats. Since cos x ≤ exp(−x²/2)
on this quadrant, the angle is at most √KL(q||p). Sum by Cauchy
and use Σ E KL(qᵢ||pᵢ) = (ln 2) Δ. This proves (2).

## Accounting for switches

Replace just Zᵢ by an independent copy, obtaining B⁽ⁱ⁾. If anything
changes, i changes. Put wᵢ = fᵢ(1−fᵢ) and for j distinct from i set

    aᵢⱼ = Pr[i,j both change]/2 = E wᵢ 1[j ∈ A △ D],
    M = Σᵢ Σ_{j≠i} aᵢⱼ,
    X = Σᵢ E (|B △ B⁽ⁱ⁾|/2 − 1)₊.

Missing alternatives contribute zero. Conditional on the other
normals the switch probability is 2wᵢ. With d = |A−D| there are
2d−1 other bits changed in a switch, so M = Σ E wᵢ + X ≤ n/4 + X.
The mean number changed for a uniform i is 2(M + Σ E wᵢ)/n.

For θ > 0 take any maximal vertex-disjoint matching of the directed
edges with aᵢⱼ ≥ θ. Either orientation qualifies. Let m be its size.
For every integer k ≥ 1 put c = 1/(k+1) + 5·3^(k−1) √θ. Then

    V ≤ c M + min(k m, X + ε M/θ).                             (3)

In particular if ε tends to zero and X = o(n), then Δ = o(n).
Take θ = √ε and k about log₃(1/ε)/8. This includes the case when
ordinary greedy on independent shifted Gaussian costs reproduces
the entire law, as then changing one cost causes at most one swap
(by greedy on the deletion and contraction, whose winners nest).

For the third alternative suppose V ≥ δn by (2) and M ≤ Cn.
Choose k then θ so c ≤ δ/(2C). Thus m ≥ δn/(2k). Discard pairs
whose source has row sum above 4Ck/δ, leaving at least δn/(4k).
For each remaining i → j the chance of both changing is at least
2θ. The chance more than 1 + 16Ck/(δθ) labels change is at most
θ/2 by Markov on the other changes. Fix any list of length at most
L ≥ 1 including j, and choose ε ≤ θ/(4L). By (1), with probability
at least θ both change within the size bound and **no** partner
of i is on the list. This requires at least four changed labels.
Rare giant switches alone cannot explain these pairs.

## Proof of the matching estimate

Use orthogonal projection onto Gaussian polynomials of degree at
most k−1, denoted by P. Put eᵢⱼ = ‖P ∂ⱼ fᵢ‖₂². Away from tie planes

    ∂ⱼ fᵢ = φ(tᵢ) (1[j ∈ D] − 1[j ∈ A]).

The functions fᵢ are Lipschitz so these are also weak derivatives.
Writing f = Φ(t), w = f(1−f), covariance with a standard normal
gives φ(t) ≤ √w. Integrating the normal over the smaller tail and
using Hölder with fourth moment three gives φ(t) ≤ 3^(1/4)(2w)^(3/4).
Consequently

    ‖∂ⱼ fᵢ‖₂² ≤ aᵢⱼ,       ‖∂ⱼ fᵢ‖_{4/3}² ≤ √24 aᵢⱼ^(3/2).

Test the projection against a unit L² polynomial of degree ≤ k−1.
Its L⁴ norm is at most 3^((k−1)/2), as proved below. Hence

    eᵢⱼ ≤ min(aᵢⱼ, 5·3^(k−1) aᵢⱼ^(3/2)).

In the normalised Hermite expansion, summing squared derivatives
counts degree d energy d times. Degrees above k therefore contribute
at most M/(k+1) to V. Degrees one through k contribute at most Σ eᵢⱼ,
and every row of e sums to at most k Var fᵢ ≤ k/4.

**Columns have the same bound.** Write Bᵢ for the membership bit,
the ith derivative of the Lipschitz minimum score. For a normalised
Hermite polynomial Hα of degree ≤ k−1 with αᵢ = 0, we have

    ⟨∂ⱼ fᵢ,Hα⟩ = E Bᵢ (Zⱼ Hα − ∂ⱼ Hα)
                = E Bⱼ Zᵢ Hα = ⟨Bⱼ,H_{α+unit(i)}⟩.

The first equality integrates by parts and conditions out Zᵢ.
The second integrates the minimum score by parts, commuting the
two adjoint operators on distinct coordinates. For αᵢ > 0 the
original coefficient vanishes. For fixed j each nonconstant
coefficient of Bⱼ through degree k is thus counted at most k times,
once per possible exponent one. This bounds the column by
k Var Bⱼ ≤ k/4.

Small edges contribute at most 5·3^(k−1) √θ M. The others touch
the 2m matching endpoints, hence contribute at most km by the row
and column bounds. Alternatively designate one symmetric partner
for each change of i. The designated part of each aᵢⱼ is at most
ε by (1), and there are at most M/θ large edges. The undesignated
parts over **all** edges sum to X, since each switch leaves 2d−2
other changes after designation. This proves (3).

### Polynomial details

The generating function exp(tz−t²/2) = Σ Hₗ(z)tˡ/√(l!) gives
orthonormality by multiplying two copies and averaging. Differentiation
lowers the index with factor √l. Take products across coordinates.
Completeness follows because a square-integrable function orthogonal
to polynomials integrates to zero against every complex exponential
by Taylor expansion and Gaussian exponential moments. Its Gaussian
weighted Fourier transform vanishes, implying it is zero (convolve
with Gaussian approximate identities). Integration by parts with
polynomial tests is valid by Gaussian decay, giving the derivative
identity also for Lipschitz functions by Parseval.

For a multilinear polynomial in independent fair signs write it
as A + σB in the last sign. Expanding the fourth moment and applying
Cauchy to the mixed term gives ‖A+σB‖₄² ≤ ‖A‖₄² + 3‖B‖₄².
Induction on the number of signs bounds this by 3^d ‖A+σB‖₂²
for degree ≤ d. Replace each Gaussian by a normalised sum of fresh
independent signs and reduce squared signs to one. Degree does not
increase and all fixed moments converge by counting pairings, giving
the asserted Gaussian bound.

[Lean](../../LinearMatroid/PriceSwitch.lean) checks rational versions
of the finite information, shortlist and matching accounting steps.
The coupling, entropy and Gaussian arguments are written proofs.

[Tight interval endpoints](TIGHT_QUOTA.md) give a projection bound under near independence for several layouts and a counterexample with certain labels.
