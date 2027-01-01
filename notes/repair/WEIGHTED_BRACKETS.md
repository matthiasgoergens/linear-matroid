# Skip prices narrower than one unit

Which coordinates actually need a price interval? A uniform
price radius charges the number of hidden bits even when most
of them see almost no demand. We can give each bit its own
radius, **even below one unit**. This removes the visible volume
term from the energy as well.

Use the [projected sum model](PRICE_BRACKETS.md#a-projected-submodular-theorem).
We seek the greedy increments in an unknown strict order of m keys of

    F(X) = min_Z [ b(Z) + Σᵢ fᵢ(X,Z) ].

The hidden cost b is integer modular. The terms are normalised
monotone integer submodular on all the bits together. Write V for
the sum of their visible singleton values. Drop unused keys.
For arbitrary positive rational widths w on **all** coordinates put

    A = Σⱼ wⱼ,    Bᵢ = max_π Σⱼ (Δπ fᵢ)ⱼ² / wⱼ,
    B = Σᵢ Bᵢ,    D = A + B.

Each maximum is over joint permutations. For any fixed 0 < η ≤ 1/2
the following expected costs suffice on every order.

* Oη(D) total labels of ordinary exact matroid calls.
* Oη(m (V/m)^η) extra comparisons when m > 0.

The ordinary calls have size at most V each. All other work is free.
In particular, for the [repeated-key reduction](../boundaries/KEY_WINDOW.md)
on v labels, **V = O(v) and D = O(v (m/v)^δ)** suffice for the
desired scale of ordinary volume and extra comparisons for any
0 < δ ≤ 1/2. This is a conditional transfer from an ordinary solver,
not a way to assume such a solver inside its own proof. With the
[current general bound](../general/FUTURE_TREES.md) the volume still
carries its factor H log₂(2H), H = 1 + log* V.

## What can the weights buy?

A uniform width gives volume O(√(d E)) where d counts all bits
and E is the sum of the maximum squared norms, with no V summand.
For example, a single rank-one term on m keys needs O(√m) ordinary
volume by this bound, even though all m keys occur. Of course one
can find that minimum by a scan with zero ordinary volume. The
advantage is that the term may occur **inside a projection**.

More generally a coordinate with singleton values aᵢⱼ across terms
can take width √(Σᵢ aᵢⱼ²). This gives volume at most a constant
times the sum of those widths. Round positive widths up to a power
of two and drop coordinates absent from every term, absorbing their
modular contribution. One may mix this bound with the rank bound
on different groups of coordinates.

For instance use m leaves with any rank h of rank R ≤ m. Add R
independent slots, truncate the direct sum back to R and give
all slots one key x. Repeat the construction t times sharing keys.
This includes the [quadratic obstruction](../batches/HEAVY_KEY.md).
Let g be the truncated rank on leaves and distinct slots Z. The
grouped rank is exactly

    min_Z [ t g(X_leaves,Z) + t Σ_{j=1}^R [x present, j absent] ].

When x is present, filling every slot cannot increase cost. When
absent use no slots. Split g into t rank terms and each penalty
into t rank-one terms on x and j minus the hidden modular part.
Thus d ≤ 2m+1 and E = 2tR. This already works with the previous
price theorem. In contrast, treating x as a single increment of
size R in each copy gives energy at least tR². The representation
matters even with optimised widths.

For a separation between width choices on the **same** presentation,
take one term of rank one on M keys and K copies of a rank-one
term on two of those keys. Use width √K on those two and 1/√M
elsewhere. Then D = O(√M + √K), whereas uniform widths cost
Θ(√(MK)) for M ≥ 3 and K ≥ 1. This compares volume certificates,
not lower bounds on solving that example.

## The rounding argument

Pin endpoint minimisers as in [the support construction](PRICE_BRACKETS.md#a-hidden-correction-for-each-sample).
Keep inherited widths. Restriction between fixed ones and zeros
cannot increase any Bᵢ by extending the permutation. Write c for
the true visible increments. There is a mixture of joint orders
whose termwise mean increments uᵢ sum to (c,−b). Define

    Mⱼ = Σᵢ 𝔼_mixture (Δπ fᵢ)ⱼ².

Then Σⱼ Mⱼ/wⱼ ≤ B. Crucially **both** Σᵢ uᵢⱼ² and Σᵢ uᵢⱼ are
at most Mⱼ. The first uses convexity, the second uses integrality
before taking the mixture. None of these quantities is needed by
the algorithm.

At a dyadic scale s ≥ 1 sample terms independently with probability
p = 1/(K s^a), where a ≥ 2 is an even integer and K a square.
For η = 1/2 take a = 2 and K = 256. Set

    Rⱼ = s^(2a+3) wⱼ,    rⱼ = p Rⱼ.

Call a coordinate narrow if rⱼ < 1. As before, the retained support
u has error e = u − p(c,−b) with 𝔼 eⱼ² ≤ p Mⱼ, and hidden prices
−u_hidden would give exactly u_visible.

* On wide hidden bits use floor(pbⱼ−rⱼ) and ceil(pbⱼ+rⱼ).
  On narrow hidden bits use **zero in both solves**.
* Let L and U be the two sampled increment vectors. On wide keys
  use the outward rounded interval from (Lⱼ−rⱼ)/p to (Uⱼ+rⱼ)/p,
  clipped to the original range. On narrow keys use **[0,0]**.

The total width is O(s^(2a+3) A). Indeed price monotonicity and
telescoping bound Σ(U−L) by the sum of the hidden price gaps,
each at most 4rⱼ on wide bits and zero elsewhere. On wide visible
bits the two rounding units fit inside 2Rⱼ.

Clip the ideal hidden prices into the box. As in the
[unweighted proof](PRICE_BRACKETS.md#price-brackets), total distance
of true counts to the intervals is bounded by the sum of hidden
clipping distances divided by p, plus visible misses. On any wide
coordinate the expected charge is at most

    𝔼 (|eⱼ|−rⱼ)₊ / p ≤ Mⱼ/rⱼ = K (Mⱼ/wⱼ) / s^(a+3).

On a narrow hidden bit the charge is 𝔼 uⱼ/p = Σᵢ uᵢⱼ.
On a narrow visible key it is cⱼ = Σᵢ uᵢⱼ. Both are bounded by

    Mⱼ ≤ K (Mⱼ/wⱼ) / s^(a+3)

since rⱼ < 1. Thus expected total distance is at most KB/s^(a+3).
No simultaneous high-probability event or union bound is needed.

## Two budgets for recursion

Use [successive band repair](PRICE_BRACKETS.md#expand-repair-and-pay-for-the-recursive-calls).
At the first scale with s^(2a+3) D ≥ V use the full ranges and
make no price calls. This includes immediate termination if D ≥ V.
The initial band costs O(D) volume. At each later scale the new
volume is O(s^(2a+3) D) and the expected mask error from the
previous band is Oₐ(KD/s^(a+3)), including at the last expansion.
Two squares with q = s^(a+2) cost at most

    4 volume/q² + 4 errors + 4q errors

in conditional expected ordinary volume, hence Oₐ(KD/s) on average.
Summing gives Oₐ(KD) locally.

Give each child widths √p times its inherited widths. Expected
child A is at most √p A and expected child B at most √p B by
additivity over terms before pinning. Thus the volume potential
shrinks by a factor at most Σ_s 2√p across all children.

For the extra comparisons use a separate potential T = m^(1−η)V^η.
There are O(1+log₂⁺(V/D)) stages. Even if D < m we need only
Oη(T) comparisons locally, for the following reason.
Each stage filters only the keys of its **new free band**. The
previous prediction is restricted to those labels without comparisons.
For stages with s^(2a+3) D < m the entire band costs O(s^(2a+3) D)
comparisons to filter by linear set maxima. This sums to O(m).
All later stages number O(1+log₂(V/m)) and each costs at most
O(m log₂(2+V/m)) by batched maxima. The product is Oη(T).

Child key count never increases and expected child V is at most pV,
so Jensen gives expected child T at most p^η T. Choose a with
aη ≥ 1 and K with K^η ≥ 16. Both sums Σ_s 2√p and Σ_s 2p^η are
then at most 1/4. The two potentials sum geometrically over the
tree. Every nonempty call has T ≥ 1, so the recursion terminates
almost surely. This proves the two asserted bounds separately.

[Lean](../../LinearMatroid/WeightedBrackets.lean) checks the integral
moment inequality, the narrow-coordinate charge, rounding width
and potential rescaling. The probabilistic and matroid arguments
are written proofs. We still lack a construction with small D for
every grouped rank.
