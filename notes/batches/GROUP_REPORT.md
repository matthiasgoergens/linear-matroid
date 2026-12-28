# Report a colour once, regardless of how many edges cross

[Joint repair](../repair/JOINT_REPAIR.md) charges the linear term once across
all rows, plus a double times a triple logarithm per erroneous bit.

[Sparse maxima](SPARSE_MAXIMA.md) improves the dependence on output
size to logarithmic. [Spanning queries](OCCURRENCE_FILTER.md) extend
the linear bound to integral submodular functions.

For every x in X we are given any collection of named groups of keys
from Y. Groups can overlap, even at the same x. Report (x,group) if
**some** key of the group is heavier than x. Let k be the number
of reports. The order of all keys is fixed before randomisation.

**Theorem.** Expected O(|X| + |Y| + k) comparisons suffice. The
algorithm does not need k. Input size and other work are free.
A key can play both roles. Equality of IDs is known for free.

This gives a [shared matroid filter](#a-linear-filter-for-many-matroids)
with cost linear in total rank, avoiding the squared ranks in the
first graph of [batch bases](BATCH_BASES.md).

## The algorithm

At a call, if either side is empty return immediately.

1. For every x find the maximum of the union of its groups by
   [batched maxima](../../THEORY.md#verification-and-sampling). Compare
   that maximum with x. Retire x if the union is empty or the test
   fails. Otherwise report one group containing this witness, and
   remove that group from x's requests.
2. Retain each Y key independently with probability 1/2, sharing
   its coin across all occurrences. Recursively solve the remaining
   requests on surviving X keys with their groups intersected with
   the sample. Keep group identities even for equal intersections.
3. For every group still unreported at the surviving x's, compare
   x with every member of that group in this call's Y. Batch these
   edges using the [few-surprises graph](BATCH_SELECTION.md#a-graph-with-few-surprises),
   guessing y ≤ x. Report the groups with any violation.

Repeated pairs can be coalesced, using any one guess if there is
a conflict. The number of erroneous guesses on distinct edges is
at most the number of erroneous occurrences. The graph cost is
O(|X|+|Y|+errors) in expectation with fresh coins. Correctness
follows by induction. Every descent with a surviving x removes
one of its groups, so termination does not depend on the coins.

## Why the errors sum to O(k)

The sum of X sizes is at most the initial size plus k, since every
x passed to a child has produced a new report. Expected Y sizes
sum to at most twice the initial size. These bounds pay for the
maxima, the direct comparisons and the base graph costs.

Consider one originally positive group at x. Imagine independent
fair thinning forever, even after the group disappears. At a step
with d positive witnesses remaining, the group can cause errors
on the return only if **all d disappear in the next thinning**.
Otherwise the recursive call reports it, or it was already handled.
The expected error contribution is therefore at most

    d 2^(−d) = Pr[exactly one positive witness survives].

This holds for d = 0 too. Sum over levels. Once the witness count
first reaches one it stays there for a geometric number of levels
of mean two, then stays zero. Thus the expected total is at most
two per positive group. Independence between groups is unnecessary.

[Lean](../../LinearMatroid/BatchBases.lean) checks the singleton occupancy
bound for every finite horizon by counting fair coin tables. The
error identity also has a bijective proof. For each missed witness
in an all-missed group flip its last coin to heads. The result has
a unique surviving witness and can be inverted by flipping it back.

## A linear filter for many matroids

Given arbitrary matroids on n common keys and their optimal bases
on a known common restriction S, report all light labels per row.
For a label outside S and a row that spans it, use one group consisting
of the fundamental support in that row's sample basis. A report
means exactly that the label is light. Handle unspanned labels
and sampled winners directly. Thus for row light counts L_i the
expected comparison cost is

    O(n + Σ_i L_i).

For a common fair sample and ranks r_i this averages to O(n + Σ_i r_i)
by [the light count bound](BATCH_BASES.md#why-two-graph-calls-are-cheap).
The theorem applies conditional on the realised sample. In particular
it does not matter that the requests depend on the weight order.

## Unordered batch bases with arbitrary ranks

Put B(r) = 1 + log₂ log₂(2+r). For any batch of matroids on n
keys, unordered minimum bases take expected

    O(n + Σ_i r_i B(r_i)²)

comparisons on each order. Take the better of this and the
[squared rank bound](BATCH_BASES.md). For a class closed under
restriction with a linear expected comparison solver, one factor
B(r_i) can be dropped.

At level j starting at zero let m be the current number of keys.
Handle all rows with log₂(2+r_i) ≤ 2^(j/2) together by batch bases,
using original ranks for eligibility. Retire these rows. For all
other rows recurse once on a common half-sample of the m keys.
Use the linear filter above on return. Solve each remaining row
separately on its light labels using the [general comparison
bound](../general/CHANNEL_RAMPS.md), or the class solver if available. Stop
on empty inputs. The rank test ensures finite depth.

Let K_j be the sum of original ranks retired at level j. Their
squared rank sum is at most K_j times 2 raised to 2^(j/2).
The batch cost at that level is therefore

    O(m · 2^(j/2) + K_j),

using log₂(2+x) = O(1+x). These costs sum in expectation to
O(n + Σ_i r_i) since E m ≤ n/2^j. The filters cost O(m) plus
O(r_i) for each continuing row. A separate solve costs in expectation
O(r_i B(r_i)) since E L_i² ≤ 6r_i² for positive ranks and
B(l) ≤ B(r) + O(l/r) for l ≥ r ≥ 1. Zero ranks are free.
Each row continues at most O(B(r_i)) times. This proves the bound.

This removes the need to sort the light lists. It still pays for
a row at several sample sizes and uses a separate basis optimisation
on return. A linear filter alone does not remove either cost.
