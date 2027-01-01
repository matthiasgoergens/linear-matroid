# Move shared quotas in two directions

[Star splitting](STAR_SPLIT.md) removes the repeated hidden cost for rows meeting one shared coordinate each and extends by a public rank gap.

Take ordinary matroid rows. Each contains at most one occurrence
of each of m visible keys and h hidden coordinates. Visible labels
in different rows are distinct, sharing a comparison key and
breaking ties publicly. A hidden coordinate z occurs in d_z rows
and has integer quota 0 ≤ q_z ≤ d_z. For a set A of **individual**
visible labels put

    f_q(A) = min_Z [ Σᵢ rᵢ(Aᵢ ∪ Zᵢ) − q(Z) ],
    R_q(A) = f_q(A) − f_q(∅).

Here Z is a set of hidden coordinates, Zᵢ its copies in row i,
and q(Z) the sum of their quotas, once per coordinate. The task
is the canonical optimum of R_q. This also solves greedy increments
of the projection in which all labels with a visible key enter
together. Drop endpoint coordinates by deletion or contraction.

Let V be visible volume and put

    B = Σ_z min(q_z,d_z−q_z),       L = 1 + log* m.

Write cᵢ for the visible win counts, aᵢ for visible multiplicities
and k = Σᵢ min(cᵢ,aᵢ−cᵢ). Here i indexes keys. Neither k nor the
counts are supplied.

**Theorem.** Both ordinary solver volume and extra comparisons
are bounded in expectation on each fixed input by

    O(m + √(m(k+B)) + √(hB) log₂(2L)).                         (1)

Thus h ≤ m/log₂²(2L) suffices to retain the minority-sensitive
bound with k+B in place of k. There is no charge for the total
number of hidden incidences. Another bound proved below is
O(√((m+h)(V+B))) for both costs. Use the better of the two by
interleaving at unit cost per comparison and per solver label.

The endpoint problem uses [retirement](RETIRE_VOTES.md). The
important distinction from directly repairing a mask of error B
is that each correction below needs only **one** thinning path.
This pays for the hidden coordinates at most O(log(2L)) times.

## Physical labels and minors

Submodularity follows by taking the intersection and union of
two minimisers. Each visible label contributes zero or one before
minimisation, so normalisation gives a matroid rank. Restricting
visible labels restricts their rows. Contracting a set of visible
labels contracts those labels in each row, since the row constants
disappear on normalisation. Duality dualises all rows and replaces
q by d−q. Indeed evaluating the row duals on A and Z and subtracting
(d−q)(Z) gives

    |A| − Σᵢ rᵢ(full) + q(all) + Σᵢ rᵢ(Aᶜᵢ ∪ Zᶜᵢ) − q(Zᶜ).

Minimise and normalise. In particular none of these operations
increases B or h. Loops and coloops can still be counted in d.

## Two corrections of total rank at most B

Increasing quotas can only **remove** greedy winners, individually.
For an earlier and a later prefix take the old minimiser at the
later prefix and the new minimiser at the earlier one. Try their
intersection at the earlier prefix with old quotas and their union
at the later prefix with new quotas. Submodularity and the quota
increase give the marginal comparison, as in
[price brackets](PRICE_BRACKETS.md#price-brackets). The total
rank loss is at most the sum of the increases, by subtracting
the objective changes at full and empty input.

Start at the corner rounding each quota to its nearer endpoint.
At zero we can omit that hidden coordinate from Z and at d we
can include it, whatever the others. Thus the corner consists
of independent row minors. First increase the coordinates rounded
to zero to their true quotas, then decrease those rounded to d.
The corner optimum differs in at most B bits from the final one.
Its minority mass is therefore at most k+B. Solve it by retirement.

For the increasing step restrict the new matroid to the old greedy
basis. This keeps every new winner, hence preserves the new answer.
Solve the **dual of this restriction** in reversed order. Its rank
is exactly the number of removed winners. For the decreasing step
apply the same argument to the dual matroids, reversing the whole
tie order as well. Complementing gives the final answer. Both
steps are exact, and their rank bills sum to at most B.

## A projected solve on a filtered leaf

We need the following sharpening of [price brackets](PRICE_BRACKETS.md).
With u visible keys and V visible occurrences, set

    d = u+h,      P = V+B,      D = √(dP).

The cost in each currency is O(D). Zero visible volume is free.
We give the details because using total row rank can be arbitrarily
expensive when quotas are near full.

Pin the hidden coordinates determined at the two endpoints as in
[the support argument](PRICE_BRACKETS.md#a-hidden-correction-for-each-sample).
This restricts or contracts rows, leaving the other quotas and
degrees unchanged. Treat each visible key as one joint coordinate
for computing counts. The row support vectors uᵢ are in [0,1],
sum to the greedy counts on visible keys and to q on hidden bits,
and attain equality at the relevant joint prefixes. The visible
counts recover the original basis: among bases with those counts
minimise the public infinitesimal tie cost, using a public order
with distinct subset sums.

Sample whole rows independently with probability p. Write d' for
sampled hidden degrees. In each hidden coordinate let b be zero
or one according to the nearer endpoint. Use sampled centre

    q₀ = b d' + p(q−b d_z)

coordinatewise. The ideal sampled quota is the sum of retained
support entries. Its noise about q₀ is the centred sampling error
of uᵢ−b on incidences. Since x² ≤ x and (1−x)² ≤ 1−x on [0,1],
the sum of second moments across hidden bits is ≤ pB. Visible
counts have the usual noise about p times the answer with total
second moment ≤ pV. No independence between coordinates is used.

If V ≤ D solve directly on V labels. Otherwise at dyadic scales
s = 1,2,4,… with s⁷D < V take

    p = 1/(1024s²),     R = s⁷ √(P/d),     r = pR.

For r ≥ 1 solve at both quota corners of q₀ ± r rounded outwards
and clipped to [0,d']. The ideal quotas already belong to this
box of feasible degrees, so degree clipping cannot increase the
distance to the bracket. Use the two visible answers, smaller
first, padded by r and divided by p with outward rounding.
The summed widths are O(s⁷D) by quota monotonicity and telescoping.
The expected total miss is at most P/r = 1024D/s⁵ by charging
each noise coordinate e its excess (|e|−r)₊/p ≤ e²/(pr).

For r < 1 simply predict zero visible counts with zero width and
make no children. The miss is at most V ≤ P < P/r. At the first
scale s⁷D ≥ V take the entire visible ranges. Thus the same
[expansion and two-square repair](PRICE_BRACKETS.md#expand-repair-and-pay-for-the-recursive-calls)
applies: at each expansion volume is O(s⁷D), expected forecast
error O(D/s⁵), and two squares at rate s⁻⁴ cost O(D/s) volume.
The first band costs O(D). The filters together cost O(D)
comparisons since D ≥ √(uV) and there are O(1+log₂(V/D)) stages.

For either recursive corner the new hidden minority is at most
pB + 2hr, measuring distance to the same chosen endpoints.
This uses r ≥ 1 and clipping, even if the nearest endpoint has
changed. Since dr = p s⁷D < pV and expected visible volume is pV,
the expected child P is at most 3pP. Hence expected child D is
at most √(3p) D. Summing both branches over the dyadic scales
gives a factor at most 4√3/32 < 1. The expected total budget is
geometric. This proves the filtered leaf bound.

## Charge one path per direction

For either rank-bounded correction recursively restrict to a fair
sample of whole visible keys. On ascent use the
[occurrence filter](../batches/OCCURRENCE_FILTER.md), then the
projected leaf solve on its retained restriction. At depth i the
expected number of keys is at most m/2^i, and expected filtered
volume at most 2B. Thus the expected leaf cost by Cauchy–Schwarz is

    O(√(mB) 2^(−i/2) + √(hB)).

The [filter comparisons](../batches/SPAN_BATCH.md) sum to
O(m + √(mB)), using log₂(2+x) = O(1+√x). Stop after
⌈2 log₂(L log₂(2L))⌉ thinnings. Solve the remaining rank problem
by the unconditional [square-root repair theorem](ROOT_REPAIR.md)
with the empty prediction. Its expected comparison cost is
O(m + √(mB)) by Jensen and the depth choice. These are actual
comparisons, with no ordinary oracle charge. This proves (1).

## Why the hidden dimension matters

For any grouped matroid on V labels make a hidden coordinate per
label, one row with the original matroid on these hidden coordinates,
and one rank-one pair per label linking its hidden coordinate to
its visible occurrence. All quotas are one, all hidden degrees two.
The projection is

    min_Z [ rank(Z) + |A−Z| ] = rank(A).

Here h = B = V. A bound O(m + √(m(k+B))) **independent of h**
would already give the [square-root grouped converse](../boundaries/KEY_WINDOW.md)
for arbitrary matroids. Resolving the dimension cost thus reaches
well beyond the case of a few shared quotas.

[Lean](../../LinearMatroid/QuotaCorners.lean) checks dual and rank
arithmetic, the two mask directions, centred variance and the child
budget. The matroid and sampling arguments are written proofs.
The [small check](../../scripts/check_quota_corners.py) tests
311,040 quota and order combinations for three uniform rows,
including 37,440 in which both corrections change the basis.
