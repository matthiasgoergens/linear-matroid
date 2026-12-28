# How likely is a random contraction to miss a set of winners?

Fix an n-element matroid, a reference basis B of rank q and any
strict cheap-first order. Release each row of B independently with
probability p, obtaining S. Contract B − S and optimise on all
remaining labels. Call the resulting free winners F(S). Write G
for the actual optimum.

**Theorem.** For every X ⊆ G and 0 < p < 1,

    Pr[F(S) misses all of X] ≤ exp(−Σ_{x∈X} λₓ(p)),
    λₓ(p) = ∫₀ᵖ Prᵤ[x ∈ F(S)] du / (u(1−u)).

The subscript u means a fresh release at rate u. No such extra
release is needed by the algorithm. These weights total exactly
q ln(1/(1−p)). For X = G the bound is an equality. For disjoint
parallel pairs, one reference row per pair, it is exact for every X.

This gives a packet prediction using the prefix promise **only in
the real order**, with a different hypothesis about the visibility
of winners. It also gives a list algorithm with a linear rather than
sublinear allowance for log list size when witnesses are short.
The general comparison conjecture still requires a way to prepare
suitable data, or another way to handle poorly visible labels.

## Why dependence does not spoil the bound

For S ⊆ T we have F(S) ⊆ F(T) by the [release identity](../projections/RELEASE_OVERLAP.md).
Indeed the greedy rank test for x in F(S) conditions on all cheaper
labels and the frozen rows. Releasing rows can only reduce this set.
In particular F(S) ⊆ G. Independence of B gives |F(S)| = |S|.

Put Y = |F(S) ∩ X| and Z = |F(S) − X|. **Both** increase weakly
with S. Write A for the event Y ≤ k, k ≥ 0, and a(u) for its
probability at release rate u. Differentiating the product masses gives

    −u(1−u) a'(u) = Eᵤ|S| · a(u) − Eᵤ[|S| 1_A]
                   ≥ (Eᵤ Y − k) a(u).                         (1)

Indeed Eᵤ[Z 1_A] ≤ Eᵤ Z · a(u) by Harris's inequality, since A is
decreasing. To see this by induction, condition on one coin and apply
the inequality on each side. The two conditional means move in
opposite directions, so their covariance is nonpositive too.
The remaining contribution uses Y ≤ k on A.

The empty sample gives a(u)>0. Divide (1) by a(u) and integrate
with k = 0 to get the theorem. Each integrand is bounded near zero
since F(∅) is empty. Summing over G uses Eᵤ|S| = qu.

For nonzero k we can instead integrate from b to p, 0 < b < p.
Monotonicity of Y and a(b) ≤ 1 give

    Prₚ[Y ≤ k] ≤ exp(−c (E_b Y − k)),
    c = ln(p(1−b)/(b(1−p))).                                   (2)

One may take b = p/(2−p) to get c = ln 2. These are lower-tail
bounds for a *fixed* X. A list or code pays for subsequent selection.

## A packet predictor that never rounds priorities

Suppose the true winners form a prefix within each of m supplied
packets. Do one release solve. Within each packet take the prefix
through its dearest reported winner, taking nothing in an unhit
packet. A maximum and a scan suffice. No packet needs sorting.
These predictions are genuine winners under the promise. For packet
i let Xᵢⱼ be its last j true winners, 1 ≤ j ≤ rᵢ, its true count.
The total expected misses are at most

    Σᵢ Σ_{j=1}^{rᵢ} exp(−Σ_{x∈Xᵢⱼ} λₓ(p)).                    (3)

Indeed missing at least j is precisely avoiding that suffix.
The same argument applies to any known lists of implications
from an observed winner to other winners. For each desired label
use the set of reporters that imply it.

A witness for x is any J ⊆ B with x ∈ F(J). If |J| ≤ d, then
Prᵤ[x ∈ F(S)] ≥ u^d, so λₓ(p) ≥ p^d/d. Witnesses are hidden,
can overlap arbitrarily and need not be supplied. If all but e
winners have such witnesses, (3) is at most

    e + m/(exp(p^d/d)−1) ≤ e + md/p^d.                        (4)

Count the exceptional winners separately. Among the others, the
jth from the end has at least j short witnesses in its suffix,
counting one per winner. There is no independence assumption
between these hits. Here e refers to witness exceptions. A real
prefix violation could cause an arbitrarily long false prediction.

In the [interleaved parallel pair example](../packets/PACKET_FLIP.md#why-not-charge-just-the-actual-prefix-error)
all d = 1. With just two packets the expected misses are at most
2/p even if the packets interleave arbitrarily. The rounding
predictor can miss a constant fraction there. Conversely in the
uniform matroid with all outsiders cheaper than every reference
row, the jth winner needs j releases. The packet hypothesis alone
does not give (4) with fixed d.

## Allow errors in the real prefixes too

Suppose now that the real winner bits have Hamming distance a
from some packet prefixes. Keep e for short-witness exceptions.
There is a variant with expected **Hamming** error

    O((a + e + m)/β),      β = b^d,   b = p/(2−p).

In each packet keep an interval of possible prefix lengths [l,r],
initially [0,size]. For s = r−l ≥ 16 put h = floor(s/4). Count
released winners among positions l+h+1 through r−h. If there
are at least βs/8, increase l by h. Otherwise decrease r by h.
When s < 16 return length l. Learn the three parts of the active
labels by ordinary linear selection, carrying the two retained
parts forward unordered. Total cost is linear by geometric decay.

Fix a nearest reference length in each packet and let u count
its bit errors plus the packet's witness exceptions. Follow the
interval until it first excludes that length. The final length
error is then at most this step's s. If s ≤ 32u/β, charge that
much and stop the analysis. At a larger step the lower cut cannot
err. If the reference length t is below l+h, all reported winners
in the middle are errors, fewer than βs/8.

For an erroneous upper cut we have r−h < t ≤ r. The width s at
each step is deterministic but the interval depends on the sample.
To avoid conditioning on previous outcomes, observe that **every**
such middle contains the same positions t−2h+1 through t−h.
This window has length h ≥ 3s/16 and at least h−u of its labels
are short-witness winners. Their expected report count at rate b
is at least β(h−u) ≥ 5βs/32. The probability of any erroneous upper
cut at that step is at most exp(−(ln 2)βs/32) by (2) on this fixed
window. Sum s times this bound over widths to get O(1/β) since
each dyadic range contains a bounded number of
steps. Add the small-width charge, the stopping error and a for
the original bit differences.

## Testing an exponential menu without sorting a sample

Fix L candidate sets of size q. The closest misses k winners.
Choose H minimising |F(S) − H| on this list. This minimum is at
most k pointwise. Apply (2) to X = G − H' for every fixed candidate
H' and take a union bound. With probability at least 1−δ,

    Σ_{x∈G−H} Pr_b[x ∈ F(T)] ≤ k + ln(L/δ)/c.

Here T is fresh. The expectation bound replaces ln(L/δ) by
ln L + 1, by integrating the tail. With the same witness condition,

    E |G − H| ≤ e + b^(−d) (k + (ln L + 1)/c).                (5)

For an exact list (k = 0) use the full integral instead to get
e + d p^(−d)(ln L + 1). If each candidate at distance t misses
at least αt short-witness winners the additive e can instead be
dropped at a multiplicative cost 1/α. This last condition concerns
only distinctions between candidates.

## The comparison costs and quantifiers

Put H₀ = 1 + log* n, R = H₀ log₂²(2H₀) and P = R log₂(2R).
By [single-use repair](../repair/REPAIR_FRONTIER.md) with the
[general solver](../general/FLOOD.md), the release solve costs expected
O(n + pqP) comparisons, using the empty prediction. The remaining
packet or menu work costs O(n) comparisons. Repair the output with
fresh coins, using the same bound with actual membership errors
in place of pq. Taking p = 1/(2P) therefore yields **exact expected
linear comparisons on the original input** for fixed d if

* e = O(n/P) and m = O(n/P^(d+1)) for real prefixes, or
* a + e + m = O(n/P^(d+1)) for noisy real prefixes, or
* e = O(n/P) and k + ln L = O(n/P^(d+1)) for a menu.

The constants may depend on d. Small n can be sorted. For the menu,
the output need not itself be a basis. Its Hamming error is twice
its misses. All estimates hold conditional on any preparation made
before drawing the sample, with free structural computation.

**Recursive alternative.** For each fixed d there exists a constant
η > 0 such that the following preparation on every instance suffices
for the general conjecture. In expected O(n) comparisons supply B and
either packets with a + e + m ≤ ηn or a menu with
e + k + ln L ≤ ηn. Expected bounds suffice. No witnesses, counts
or error bounds are inputs. This allows even exp(ηn) candidates
under the visibility condition. Compare [sorted sample testing](THRESHOLD_LIST.md),
which needs no visibility condition but pays for sorting.

To verify the recurrence use [one pass of four-corner repair](../repair/SQUARE_REPAIR.md)
at rate 1/8 after the prediction. Its total expected recursive
volume is at most n/4 + 16 times the expected Hamming error.
For the initial release solve use t nested half-samples and filters
as in [release overlap](../projections/RELEASE_OVERLAP.md#paying-for-the-exact-projection)
with p = 2⁻ᵗ. The bottom sample costs at most pn labels in expectation,
and t returning calls each cost at most 2pq labels. First choose t
so (1+2t)p ≤ 1/4. Then choose η so the Hamming error from the packet or
menu bound is at most n/64 for sufficiently large n. Sort below this
constant cutoff. This gives at most 3n/4 total expected child size
and expected O(n) nonrecursive comparisons. Equivalently take the
maximum optimal expected comparison cost per label up to a size
ceiling and charge each child to that maximum. All children have
size at most the parent. Moving the 3/4 term to the left gives a
uniform bound without a strict-size assumption on individual calls.

## Verification

[ReleaseTail.lean](../../LinearMatroid/ReleaseTail.lean) proves the product
correlation inequality and (1) in covariance form over rational
release coins assuming monotonicity of both counts. Individual
monotonicity is in [CrossRelease.lean](../../LinearMatroid/CrossRelease.lean).
Differentiation, integration and the algorithmic consequences are
written proofs. Run `python3 -B scripts/check_release_tail.py` to check
the score at every integer tolerance and the tail and packet bounds
on small binary instances. The checker integrates Eᵤ Y/u exactly,
dropping the factor 1/(1−u) to use rational arithmetic.
