# Solve two perturbed samples to bracket many counts

[Centring hidden quotas](QUOTA_CORNERS.md) replaces total hidden incidence by distance to the nearer endpoint for ordinary row terms.

[Individual widths](WEIGHTED_BRACKETS.md) remove V from the volume potential and permit skipping narrow coordinates.

Suppose there are m types of applicant. Type i supplies bᵢ ≥ 1
applicants at one price, V = Σ bᵢ. There are arbitrarily many
teams. Each team accepts at most one applicant per type and the
types it accepts must be independent in its own arbitrary matroid.
Maximise the number accepted, then minimise cost. Ties are public.

**Result.** We can recover the exact answer using, in expectation
on every order,

    O(√(mV)) comparisons plus O(√(mV)) ordinary matroid solver volume.

Volume counts the total number of labels sent to ordinary exact
minimum basis calls. This extends [count bands](COUNT_BANDS.md)
from independent rows to rows competing for the same applicants.
The number of teams and even the total size of their type lists
are absent. All structural work, including assignment reconstruction,
is free. With the [general solver](../general/FUTURE_TREES.md) the
comparison bound is O(√(mV) H log₂(2H)), H = 1+log* V. A linear
ordinary solver would give O(√(mV)) comparisons.

The difficulty with one sample is that a small imbalance spread
over many hidden variables can concentrate in **one** visible
count. The second-moment bound holds before minimisation. We
apply it there by choosing a box of possible hidden prices.
Only two opposite corners require solving.

## A projected submodular theorem

Let X be a subset of m visible keys and Z a subset of h hidden bits,
with d = m+h > 0. Compute the successive increments in a hidden
strict key order of

    F(X) = min_Z [ b(Z) + Σᵢ fᵢ(X,Z) ].

Here b is an arbitrary integer modular cost, and each fᵢ is a
normalised monotone integer submodular function on the joint bits.
A general integer submodular term can be normalised by subtracting
its last marginal on every coordinate and its constant. Keep the
hidden linear part in b and add visible offsets back at the end.

Write aₓ = Σᵢ fᵢ({x}) on visible keys and V = Σₓ aₓ. Define

    P = V + Σᵢ max_π Σⱼ (Δπ fᵢ)ⱼ²,     D = √(dP).

The maximum in each term ranges over all joint orders and Δ denotes
greedy increments. For an ordinary rank term this maximum is its
rank, irrespective of arity. We obtain **O(D) extra comparisons
and O(D) ordinary volume**. No term needs a fast solver. Partial
minimisation preserves submodularity by taking the meet and join
of minimisers. Visible increments are integers between zero and aₓ.
The [symmetric copy construction](COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies)
therefore uses at most V labels after subtracting F(∅).

For the application use one hidden bit per type and the formula

    min_Z [ Σ_team r_team(Z) + Σ_{i ∈ X−Z} bᵢ ].

This is the matroid union rank on applicants of the indicated types,
by using parallel copies within each team. In the union minimum,
once a type is included one can include all its available copies.
Types not in X can be omitted. Restrict team ranks to a greatest
minimiser at full input. This preserves every answer by nesting
of greatest minimisers. The sum of restricted ranks is at most V
by testing the empty set at full input. A type outside this minimiser
contributes a modular term. For the others use bᵢ separate terms
[xᵢ present, zᵢ absent], adding [zᵢ present] to each and subtracting
it in the hidden modular cost. Each normalised term is rank one on
two bits. Thus P ≤ 3V and d ≤ 2m. The counts give the canonical
answer by taking the cheapest tied copies. This also works for
a grouped rank given by the formula, by [count decoding](COUNT_REPAIR.md#from-counts-to-answers).

## A hidden correction for each sample

At every call fix the hidden bits present at the greatest minimiser
for empty input and absent at the greatest minimiser for full input.
These minimisers are nested by uncrossing. Normalise each restricted
term again by subtracting its constant. This operation cannot increase
P. Any order of the remaining coordinates can be placed between
the fixed ones and fixed zeros. Its increments are a subsequence
of the original joint increments, and singletons can only shrink.
We may keep the old numerical upper bounds.

Write c for the actual visible increments. As in the
[atom support argument](../adaptive-tests/ATOM_PILOT.md#the-sample-lemma),
there are vectors uᵢ in the base polytopes of the individual terms
satisfying

    Σᵢ uᵢ = (c,−b),      Σᵢ ‖uᵢ‖₂² ≤ P.

Indeed (c,0) meets every joint subset bound including b and has full
equality since both endpoint minima are attained at their corresponding
joint endpoints. Subtract b and express the resulting base vector
as a convex combination of joint greedy vectors by prefix telescoping
and separation. Apply the same mixture to every term and use convexity
of squared norm. At each true prefix X and its minimiser Z every term
meets its own bound with equality, since the slacks sum to zero.

Keep terms independently at rate p. Put u = Σ_kept uᵢ and
e = u − p(c,−b). Then 𝔼 ‖e‖₂² ≤ pP. In the sampled problem the
hidden modular cost

    b* = −u_hidden = p b − e_hidden

would give visible increments exactly u_visible. The support
inequalities give the lower bound at each prefix and the same
original minimiser gives equality. This is only an analysis device.
The actual algorithm has no access to u, c or e.

## Price brackets

At scale s = 1,2,4,… choose

    p = 1/(256s²),    R = s⁷ √(P/d),    r = pR.

Using **the same retained terms**, solve recursively with hidden
modular vectors floor(pb−r) and ceil(pb+r), rounding coordinatewise.
Write L and U for the two visible increment vectors.

Increasing any hidden price increases visible increments weakly.
For nested visible sets A ⊆ B take the high-price minimiser at B
and the low-price one at A. Try their intersection at high price
on A and their union at low price on B. Submodularity and the
nonnegative price difference give the comparison by subtraction.
The increases telescope to at most the sum of the price increases,
since the minimum at full input rises by at most that amount and
at empty input cannot fall. By changing prices one coordinate at a
time, arbitrary changes cost at most their ℓ₁ norm in ℓ₁ increment
distance. In particular

    L ≤ U,      Σₓ (Uₓ−Lₓ) ≤ 2h(r+1).

Clip b* into the two price bounds. Its visible increments lie
between L and U and differ from u_visible by at most
Σ_hidden (|eⱼ|−r)₊ in ℓ₁. Give each visible key the count interval

    [ floor((Lₓ−r)/p), ceil((Uₓ+r)/p) ] clipped to [0,aₓ].

Both endpoints are clipped by the same monotone map. The sum of
interval widths is at most 2d(R+1/p+1). The sum of distances of the
true counts to these intervals is at most

    (1/p) Σ_all (|eⱼ|−r)₊ ≤ ‖e‖₂²/(pr).

Hence its expectation is at most P/r = 256D/s⁵. When P ≥ d
the total width is O(s⁷D). These are the only two estimates needed.
In particular we never assert that visible count errors after the
projection have small second moments.

## Expand, repair and pay for the recursive calls

Stop and pay for an ordinary solve when P ≤ d, since V ≤ P ≤ D.
Otherwise take J least with 2^(7J) D ≥ V. At j < J compute the
above intervals with s = 2^j. At J take the entire count ranges,
with no subcalls. On the **original symmetric matroid of this call**
contract each lower prefix and delete the tail above the upper
endpoint. Solve the remaining band. Lift by including all contracted
copies, allowing infeasible predictions. The lifted mask differs
from the true answer by at most twice the sum of count distances
by [forcing stability](COUNT_BANDS.md#a-repair-lemma-with-individual-error-scales).

Pay for the first band directly. Each later band has size O(s⁷D).
Use the preceding lifted mask restricted to the new free labels as
forecast. Its expected error is O(D/s⁵) by the triangle inequality
through the full true answer. **No nesting of random intervals is
required.** Apply two levels of [square repair](COUNT_BANDS.md#two-squares-at-each-expansion)
at rate 1/q with q = s⁴. With size N and k errors the expected
ordinary volume is at most

    4N/q² + 4k + 4qk,

so the unconditional bill is O(D/s). Sum geometrically. The
filters cost O(m log₂(2+V/m)) comparisons per stage by batched
maxima (zero when m = 0). There are O(log₂(2+P/d)) stages since
V ≤ P. The total fits O(D) by monotonicity of the log perspective
in m ≤ d and log₂²(2+P/d) = O(√(P/d)). Zero visible keys are free.

Each recursive price solve inherits expected P at most pP since
the budget is additive over terms, and the new modular part is free.
The expected sum of child D values is therefore at most

    D Σ_{j≥0} 2/(16 · 2^j) = D/4.

The two calls at a scale need not be independent. Expected total
potential is geometric. Positive budgets are integral, so this
analysis tree is finite almost surely after ignoring zero-cost leaves.
Induction gives exact answers. Ordinary solver volume and extra
comparisons are both O(D). In the application every ordinary call
has at most V labels since subsampling and pinning never increase
visible singleton bounds.

## Scope

For an arbitrary grouped matroid we can always take its grouped
rank as one term. The sum of squared increments can then cost
the square of the typical multiplicity per key. The result becomes
useful when a presentation disperses these increments over several
terms without requiring too many hidden bits. It remains open how
to do this, even approximately, for all grouped ranks.

[Lean](../../LinearMatroid/PriceBrackets.lean) checks the uncrossing
inequality given the two candidate bounds, scalar clipping, movement
and the two-level charge. The support construction and full recursion
are written proofs. The [checker](../../scripts/check_price_brackets.py)
tests 38,880 small two-type configurations, including 4,834 with
positive error after clipping, using four rank-one teams.
