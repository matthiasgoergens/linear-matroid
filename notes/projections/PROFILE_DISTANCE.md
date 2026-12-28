# How many intervals can a bad projection spoil?

Use the [improving intervals](../exchanges/PROFILE_THINNING.md) of a reference
basis B for one fixed, strict cheap-first order. Each interval starts
at a missing winner and ends at a wrong row. Write I(B) for the
collection. A family K of intervals is upward closed if it contains
all enlargements of its members. Write N(B,K) = |I(B) ∩ K|.

**Distance theorem.** For any two bases A,B, simultaneously for all K,

    N(A,K) ≤ N(B,K) + |A − B|.                                  (1)

Equivalently, after dropping at most |A − B| intervals of A, one
can inject the rest into containing intervals of B. The same map
works for all K. This is a stability statement about the entire
matching even when changing one basis element reroutes many pairs.

**Approximate merge.** Take any pool D containing B. Let C be the
minimum basis on D. For any release T ⊆ B write F(T) for the free
winners after contracting B − T. Put e(T) = |F(T) − D|. For every K
let R(K) be the right endpoints of the old intervals in K. Then

    N(C,K) ≤ |R(K) − T| + e(T).                                 (2)

Thus we may miss some projected winners, and include arbitrary
extra labels. No answer on T has to be computed. All inequalities
hold even for T and K chosen after seeing D and C.

## Two copies in one scan

Create two parallel copies of each label. The background copies are
always present and ordered from cheap to expensive. The optional
copies are also in that order. Immediately before the optional
copy of b, ensure that the background scan has reached exactly

    P_b = {x cheaper than b : [x,b] belongs to K}.

This is a cheap prefix, and the prefixes only grow as b becomes
dearer. Finish the background scan after the last optional copy.
This order is for the proof only.

Include the optional copies of a basis A. At b in A the predecessors
represent P_b and the cheaper rows of A. By the
[partner test](../exchanges/PROFILE_THINNING.md#why-an-endpoint-can-only-move-inwards),
the optional copy is rejected precisely when b ends an interval
in K. Thus N(A,K) counts rejected optional copies.

This count is monotone under adding optional copies to *any* set.
Old rejections persist by diminishing returns. Each insertion
increases it by at most one. Indeed all scans have the same total
rank and background winners can only disappear, so the number of
optional winners cannot decrease. Start at A ∩ B and use the upper
bound towards A and monotonicity towards B. This proves (1).

For the matching claim take any subset of I(A) and let K consist
of all intervals containing at least one member of that subset.
Its neighbours in I(B) are exactly the intervals counted by N(B,K).
Add |A − B| universal dummy neighbours and apply Hall's theorem.
Conversely a matching with that many exceptions implies (1).

The constant is sharp even on a single rank-one pair. The two
bases differ by one exchange and only one has an improving interval.

## Merge with an incomplete pool

Temporarily add F(T) to D, giving optimum C'. Its ground set contains
the entire lifted projection (B − T) ∪ F(T). The exact merge and
thinning rules imply N(C',K) ≤ |R(K) − T|. Every winner of C' still
in D survives restriction to D. Hence |C' − C| ≤ e(T), and (1) gives
(2). The matching formulation again follows by adding e(T) dummy
neighbours, using only the old intervals ending outside T.

For a distribution on T releasing each row with probability at least p,
conditional on D and the true order, put ε = E_T e(T). Then

    N(C,K) ≤ (1−p) N(B,K) + ε.                                   (3)

This uses the **average** number of missed winners. For m equally
weighted colour classes the price is total misses divided by m.
There is also a simultaneous fractional assignment. Give each old
interval capacity 1−p and add a dummy of capacity ε. Every new
interval can send one unit to containing old intervals and the dummy.
Indeed (3) gives all the fractional Hall inequalities by the same
upward closure argument. Equivalently average the separate integral
matchings from (2), each of which avoids the released rows.

## One training sample, no test solves

Let q = |B| > 0. Train on a random independent rate-b release S,
0 < b ≤ 1. Use the pool

    D = B ∪ ⋃_{|J|≤2} F(S ∪ J).

It costs one solve on S plus expected O(n) comparisons by the
[pair search](TABLE_ROUTE.md). Compute C once. For any 0 < p ≤ b/4,
apply (3) to an independent rate-p test T. By
[cubic coverage](CROSS_RELEASE.md), E_S ε ≤ q p³/b². Consequently

    E_S max_K [ N(C,K) − (1−p) N(B,K) ] ≤ q p³/b².              (4)

The maximum is **inside** the expectation. A guarantee on each fixed
prefix separately would not justify this step. The test is entirely
hypothetical. Neither the algorithm nor the analyst needs to guess
the worst family before training.

For example fix a scale 1 ≤ h ≤ q and put p = (b/4)√(h/q).
With probability at least 7/8, simultaneously for *all* upward
families containing at least h old intervals,

    N(C,K) ≤ (1 − (b/8)√(h/q)) N(B,K).

Indeed the right side of (4) is ph/16, and Markov bounds the chance
of exceeding ph/2 by 1/8. This applies to all cheap prefixes with
deficit at least h, and even unions of arbitrarily many such crossing
tests counted without multiplicity. At every scale we also get the
deterministic gain min(2,N(B,K)) by taking up to two rows in R(K)
as T in (2). Their projections are covered by monotonicity.

For comparison cost set L = H log₂²(2H), H = 1 + log* n and
f = L log₂(2L). Training costs expected O(n + bq f) and the final
merge costs expected O(n + f E|D − B|) by the
[rank bounds](../exchanges/PROFILE_THINNING.md#comparison-cost-and-limits).
If b ≤ 1/f we can cap the pool calculation as follows. Once D is
known, if |D − B| > n/f, return those certified outside winners
instead. Otherwise compute C. This takes expected O(n) comparisons.
The 7/8 statement bounds the probability of returning C **and**
violating the guarantee, without conditioning on the branch.
It does not guarantee a constant fraction of correct memberships
in linear comparisons. In particular a uniform matroid can still
concentrate the entire pool on a short cheap prefix.

## Verification

[ProfileDistance.lean](../../LinearMatroid/ProfileDistance.lean) proves
the two-copy scan count inequality for arbitrary fixed and optional
masks in a rank oracle. The interleaving and interpretation as
intervals, Hall argument, and probability calculation are written
proofs. [The test](../../scripts/check_profile_distance.py) independently checks
the interleaving and enumerates every subset of the output intervals
and every release on 2,000 small binary and Vámos examples. It checked
13,140 scan counts and 73,454 Hall inequalities. In 12,419 tests
with positive misses the allowance was attained.
