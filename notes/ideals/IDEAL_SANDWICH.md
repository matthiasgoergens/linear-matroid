# Signed rank predictions on possible prefixes

[Random starting bases](IDEAL_POLAR.md) extend the comparison bound to
real coefficients and give a sharp logarithmic separation between
pairwise submodularity defect and simultaneous expected deficit.

The [ticket argument](IDEAL_GAP.md) extends to **arbitrary integer
supermodular functions**. This permits a signed sum of rank predictions
with quite different algorithms on the positive and negative terms.

Fix a partial order of known comparisons. Write I for its ideals,
the possible cheap prefixes. Assume M is a matroid and g is integer
valued with

    g(S) + g(T) ≤ g(S ∪ T) + g(S ∩ T)    for S,T in I.
    lo ≤ g(S) − r_M(S) ≤ hi             for S in I.

**Theorem.** With no new weight comparisons one can choose a single
basis B of M with

    r_M(S) − |B ∩ S| ≤ hi − lo           for every S in I.

Thus expected O(n (1 + hi − lo)) additional weight comparisons give
the exact answer under every compatible order by [prefix repair](../repair/PREFIX_REPAIR.md).
There is no assumption on monotonicity, normalisation or sign of g.
Free unweighted computation is essential to this statement.

[Lean](../../LinearMatroid/IdealSandwich.lean) proves the construction
and error estimate from matroid rank axioms. The comparison cost
uses the separate prefix-repair analysis.

## An asymmetric composition rule

For example suppose on the current ideals that

    r_M(S) ≈ Σᵢ aᵢ r_{Nᵢ}(S) − c(S)

where the difference has range d, the coefficients are nonnegative
integers and c is any integer submodular function. Solve the Nᵢ with
positive coefficients, once each. Add their fundamental exchange
inequalities. On the refined ideals each positive term is a modular
count of its known winners, and −c is supermodular. The theorem now
gives an exact solver with expected O(n (1+d)) extra comparisons.

**No optimisation over c is required.** It can include arbitrarily
many negatively weighted matroid ranks. A signed modular correction
using public integer weights is also free. Nothing requires the
ranks to agree away from the ideals. One can decide the coefficients
after seeing the auxiliary answers, and even fit them by exhaustive
structural search. This rule uses additive combinations. It does not
apply directly to [a minimum of ranks](../boundaries/TWO_RANKS.md).

As a special case, after solving a relaxation R one can subtract an
estimate of its rank excess on the remaining ideals. A very large
excess is harmless if the estimate is submodular and the remaining
error has small range. Whether a useful such estimate exists is a
structural question. In particular the actual excess on those ideals
is supermodular, so using it directly would generally have the wrong
sign.

## A direct proof of the integral sandwich

Subtract hi from g. We now have demands g(S) ≤ r_M(S) on ideals.
It suffices to meet each demand by an independent set, then extend
to a basis. Maintain a remaining ground U, initially all labels,
and a current matroid L, initially M. The invariant is

    g(S) ≤ r_L(S ∩ U)                     for every original ideal S.

Pick any x in U. If removing x from U preserves the invariant, remove
it. Otherwise there is an ideal S such that with A = S ∩ (U − x),

    g(S) > r_L(A).

Consequently x belongs to S and raises rank over A. Select x, remove
it from U, contract it in L and subtract one from every demand whose
ideal contains x. This preserves supermodularity because the subtracted
function is modular.

For an ideal containing x the invariant follows immediately by the
contraction formula. For an ideal T omitting x put D = T ∩ U. Then

    g(S) + g(T)
      ≤ g(S ∪ T) + g(S ∩ T)
      ≤ r_L(A ∪ D ∪ {x}) + r_L(A ∩ D)
      ≤ r_L(A) + r_L(D ∪ {x}).

The final inequality is submodularity on A and D ∪ {x}. Subtract
the strict witness inequality and use integrality. This gives

    g(T) ≤ r_L(D ∪ {x}) − 1,

exactly the required rank after contraction. At exhaustion all
residual demands are nonpositive. The selected labels are independent
since every contraction used a nonloop.

## Exact variational interpretation

Minimise the width hi − lo over all integer supermodular predictors.
The result is the minimum over bases B of the maximum deficit on
any possible prefix. The theorem proves one inequality. For the
other use the modular predictor |B ∩ S|, exact at the empty ideal
and never above rank. Thus allowing negative coefficients and joint
bonuses can simplify constructing a certificate but cannot improve
on the best basis for the simultaneous deficit objective.

Integrality matters. For the rank-one uniform matroid on two labels
with no comparisons, the real predictor |S|/2 has error range 1/2,
whereas either basis misses a singleton by one.
