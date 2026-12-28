# Random release, sorting and LP prices

Fix any starting basis B of a rank r matroid on n labels. Release labels
in uniformly random order independent of B and the weights. At time t
the released set is K. Contract B − K and delete all other unreleased
labels. Return the minimum basis of the minor, or equivalently lift it
by adding B − K. Use strict weights. The question concerns the sequence
of unordered answers, even if computed offline. We count comparisons.

**Results.** Uniform matroids take O(n) expected comparisons for every
fixed B and weight assignment. A root quota with disjoint pair quotas
can require Ω(n log n) expected comparisons on a worst-case assignment,
even with a random weight-oblivious B. Its root LP price can drift by
Ω(n) ranks at a half sample. These claims concern the stated independent
release order. They leave room for coordinated releases, different
initialisations and algorithms needing only the final answer.

## Uniform matroids

Use linear selection once to label the r globally cheapest items L.
At time t the free solution takes the cheapest k = |B ∩ K| released
labels. Write l = |L ∩ K|. Relative to L ∩ K we need only remove the
l−k dearest cheap labels or add the k−l cheapest expensive labels.
The discrepancy is a random permutation walk with equal numbers of
+1 and −1 and the remaining steps zero, since |L| = |B|.

Use epochs m ≤ t ≤ min(2m,n) for powers of two m, and b = ceil(m^(3/4)).
The probability of ever needing more than b corrections in an epoch
is O(1/sqrt(m)). Here is an elementary maximal bound. Write S_t = k−l.
For t < n, S_t/(n−t) is a martingale since the remaining sum is −S_t.
For t ≤ n/2, E S_t² ≤ t by the nonpositive covariance of distinct draws.
Up to u = min(2m,floor(n/2)), stop the martingale at the first crossing
of |S_t| > b or at u. Its expected square at stopping is at most its
expected square at u, by conditional Jensen at each step. Thus the
crossing probability is at most 4u/b². If the epoch reaches past n/2,
use the reversed walk for the remaining times, with u = floor(n/2) ≤ 2m.
The endpoint t=n has zero discrepancy.

On failure sort the first min(2m,n) labels for O(m log(2m)) comparisons.
The failure test uses counts alone. Otherwise use linear selection to
keep the b dearest cheap labels of the first m (or all if fewer), and
symmetrically the b cheapest expensive ones. During the epoch retain
each new label beating the corresponding initial boundary, retaining
all on a side that started with fewer than b. A discarded label can
never be needed because b better candidates already precede it.

There are O(b) expected candidates. Condition on the unordered population
of the epoch through min(2m,n). If there are more than b cheap labels,
scan them from dearest until b among the first m have appeared, or until
exhaustion. Extend the scan to a fixed order of the whole population.
The expected position of the b-th marked label is b(N+1)/(m+1) ≤ 2b
for N = min(2m,n), by symmetry of the m+1 gaps around the marks.
This bounds the number retained. The other side is identical. This
expectation is unconditional on success, so it also bounds the cost
charged on successful epochs. Sort the retained candidates to answer
every query in the epoch. Expected cost is

    O(m + b log(2m) + sqrt(m) log(2m)) = O(m).

Sum over epochs. This is an offline variant of the [prefix median
idea](../heaps/PREFIX_MEDIANS.md). It allows correlation between weight and B.

## A laminar obstruction

Take 2m pairs with capacity one apiece and root capacity m, so n = 4m.
In each pair independently pick one of its two labels uniformly to be
useful. All other labels are expensive fillers. Choose m pairs uniformly
to have cheap useful labels. The remaining m useful labels, called X,
have intermediate weights in uniformly random relative order. Fix any
strict orders within the cheap and filler bands independently of X.

Fix any B before seeing these choices. Give each label an independent
uniform release time in [0,1]. The order is uniform. Inspect time 1/2,
equivalently an independent binomial checkpoint along the random order.
Let j be the number of cheap pairs represented in B. Its mean is m/2
and j ≥ m/4 with probability at least 1/3 since j ≤ m.

Call a useful label available when released and its pair contains no
frozen B label. Condition on the cheap pairs. In a pair outside B this
has probability 1/2. In a represented pair it has probability 3/8,
since with probability half the useful label is the B label itself,
and otherwise both releases are necessary. Write H for the number of
released B labels, C for available cheap labels and A for available X.
Then

    E H = m/2,    E C = m/2 − j/8,    E A = 3m/8 + j/8.

Each count is a sum of independent indicators across pairs, with
variance O(m). The counts need not be independent of each other.
By Chebyshev and a union bound all three are within m/128 of their
means with probability 1−O(1/m). On that event with j ≥ m/4, the
checkpoint solution has

    min(max(H−C,0), A) ≥ m/64

free X labels. The count is independent of their relative order.
The released members of B always provide enough labels for completion.

### Reading a sorted subsequence from sets

Every one of these checkpoint X labels stays available forever. At the
end all m cheap labels are selected, so each checkpoint X label must
leave. Record its **last** selected time. Whenever a dearer checkpoint
label is selected, every cheaper checkpoint label is selected too.
Each is its pair's cheapest label, so the root simply takes the cheapest
available pair representatives.

At most one previously selected free X label can leave in one step.
Releasing an outsider adds at most one new pair representative or
improves one. Releasing a frozen basis label opens one pair and adds
one slot. Consequently the last times strictly order the checkpoint
labels from dearest to cheapest, even if labels re-enter.

Fix the choices other than the order of X, including the release
schedule and checkpoint. For a checkpoint count q, each answer trace
identifies q distinct X labels in a particular relative order. At most
m!/q! permutations have that order, even though the subset is chosen
by the trace. Every leaf therefore has probability at most 1/q! under
the uniform permutation. The mean comparison depth is at least log₂(q!)
by the binary tree entropy bound. With constant probability q ≥ m/64.
Averaging gives Ω(m log m). This holds for each fixed weight-oblivious
starting basis and exact algorithm tape, hence also for random choices
independent of the input and of the release order. Some fixed input
has this expected cost. Sorting once suffices for all queries.

## LP dual interpretation

For the free problem discard blocked pairs. With H slots and available
label sets E_i per unblocked pair, minimise the sum of w_e x_e over
nonnegative x, with total H and each pair sum at most one. The LP dual is

    maximise H λ − Σ_i μ_i
    subject to λ − μ_i ≤ w_e for e in E_i,     μ_i ≥ 0.

Here λ is unrestricted. For nonempty pairs put v_i = min w_e in E_i.
For fixed λ take μ_i = max(0, λ−v_i), zero for empty pairs.
The objective has slope H minus the number of pair minima below λ
between breakpoints. For interior H every optimal root price lies in
[v_(H), v_(H+1)]. The cheapest H minima attain the same value, proving
integrality of this optimum directly. At the endpoints the corresponding
interval extends to infinity on one side. This is LP duality throughout.

At the final time every optimal λ is at most the cheapest X weight.
At a good checkpoint every optimal λ is at least the q-th cheapest X
weight globally. Thus even choosing the closest dual optima leaves
at least q−2 intervening X labels. This is a comparison-invariant
discrepancy. The checkpoint is exactly the [basis-based random
minor](../sampling/RANDOM_MINOR.md) with independent half releases. Both the minor
rank and its size concentrate around half their original values.

The price interval endpoints and the signs of the slacks can be found
by comparisons. Numerical multipliers need not be. Even a single root
price chosen as the lower endpoint throughout the release trace can
expose order information, but the lower bound above needs only bases.

## Blocked release restores linear comparisons

For any partition into nonempty groups of capacity one under a root
quota, release whole groups in uniform random order. The represented
groups of B form a basis of the uniform matroid on groups. At group
boundaries each released group contributes its minimum as a candidate.
Find these by a total of at most n comparisons and apply the uniform
theorem to their fixed weights. This gives O(n) expected comparisons.

For pairs one can even report the intermediate single-label answers.
In represented pairs release the nonbasis label first. It is blocked
until the basis label is released. In unrepresented pairs release
the cheaper label first, so the second changes nothing. This order uses
weights within unrepresented pairs. For a weight-oblivious order inside
the pairs, the intermediate step in an unrepresented pair instead
needs at most one comparison with the current worst selected free
representative, if any. Its identity can be provided by the uniform
algorithm by retaining one additional boundary candidate on each side
(use b+1 throughout). If no expensive label is selected, the worst
selected cheap label has reverse rank at most b+1 among released cheap
labels. The represented-pair order needs only B. Thus a correlated
release permutation chosen without weights also suffices.

## Verification scope

[Release.lean](../../LinearMatroid/Release.lean) checks the checkpoint
arithmetic, strict last-time ordering under explicit monotonicity and
single-exit hypotheses, and a uniform band inequality. The probabilistic,
algorithmic and LP arguments are written proofs.
[scripts/check_release.py](../../scripts/check_release.py) checks the two-slot gadget for all
24 bases and 40,320 orders with one fixed cost ordering up to symmetry.

[Batching releases](RELEASE_BATCH.md) gives tight laminar bounds for
logarithmic and fixed-fraction growth schedules.

[Guaranteed price bands](../prices/PRICE_BANDS.md) separates LP nonuniqueness
from uncertainty due to incomplete comparisons.
