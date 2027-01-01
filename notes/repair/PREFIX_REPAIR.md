# One round improves every deficient prefix

[Local price windows](WINDOW_CUT.md) give exact repair at a different scale for each label, with a sharp formula for the effect of retiring correct decisions.

[Stopping auxiliary repair early](../prediction/TAIL_VOTES.md) gives linear comparison duels when most true anchor prefixes have bounded directed cut value.

[Prices for known comparisons](../projections/TRANSFER_LAYERS.md) give a certified deduction from the initial fractional area before repair.

[Repair on a cover](COVER_REPAIR.md) charges only matching endpoints
and allows the comparison cover to be chosen in hindsight.

[Half elimination](../projections/HALF_ELIMINATION.md) recovers hidden
adjacent pivotal pairs from their union and one exterior solve.

[Mean-position prices](../ideals/AREA_GAIN.md) give the optimal posterior choice
of starting basis and the exact expected area saved by a comparison.

Let B be **any** basis, G the minimum basis in strict weight order, and
Pᵢ the i cheapest elements. Define

    dᵢ = r(Pᵢ) − |B ∩ Pᵢ|,    k = max dᵢ,    A = ∑ dᵢ.

**Theorem.** A deterministic update using two batches of set extrema
reduces every positive dᵢ by at least one, simultaneously. It leaves
every zero unchanged. The first batch suffices for the swaps. The
second finds additional labels to retire. Using randomised set extrema
we obtain an exact Las Vegas algorithm with expected comparison cost

    O(n + A) ⊆ O(n(1+k)).

It needs neither k nor any prefix as input. The actual weights can be
arbitrarily spaced. A equals the sum of the positions of B minus the
sum of the positions of G, by summing the prefix counts. This parameter
differs from the [number of wrong labels](REPAIR.md).

## Parallel update

For each b ∈ B compute the cheapest member f(b) of its fundamental
cocircuit, consisting of b itself and all outsiders exchangeable for b.
For **each distinct nominee x**, remove the heaviest b with f(b)=x
and insert x. Do all replacements simultaneously, using the old rows.
A self-nomination replaces the label by itself. The groups are disjoint,
so choosing their heaviest members costs at most |B| more comparisons.
The rows and their [set minima](../../THEORY.md#verification-and-sampling)
use expected O(n) comparisons even if they have quadratic total size.

**The result is a basis.** Let W be the distinct nominees, C the
members of B left after removing one representative per group.
For x ∈ W let b be its removed representative. The hyperplane
spanned by B − b contains C and every label cheaper than x, and
excludes x. Thus in M/C greedy selects x. The |W| nominees fill
the rank of M/C. In particular C ∪ W is a basis and all nominees
are global winners. There is no assumption that arbitrary individually
legal swaps can be carried out together.

**Every deficient prefix gains.** Fix P with r(P) > |B ∩ P|. Choose
an x in P outside the span of B ∩ P. Some b outside P can be replaced
by x, since the fundamental circuit of x cannot lie in (B ∩ P) + x.
Then f(b) is in P, while the heaviest representative nominating f(b)
is outside P. This replacement crosses the boundary. Every other
replacement moves weakly towards the cheap end. This proves the
simultaneous claim. It explains the heaviest-representative rule:
choosing another representative might waste the crossing.

Repeat until every row nominates itself. Greedy fills every prefix
to its rank, so all deficits vanish exactly at G. There are at most k
changing rounds and one final check. On the uniform matroid starting
with the expensive half, all rows first nominate the same outsider
and exactly one swap occurs per round. Thus the round bound is sharp
for this update. It does not give linear comparisons in full generality.

## Charge only unresolved labels

On the old basis, also compute the heaviest member of each outsider's
fundamental circuit. If the outsider is itself heaviest, delete it as
a certified loser. This includes loops. Such an outsider cannot have
been nominated. Contract every distinct nominee after the update.
All these fixings agree with both the new basis and G. Recurse on the
new basis restricted to the remaining minor. The greedy optimum of
that minor is G with the fixed winners removed.

Track deficits at the original thresholds, even those which no longer
have a surviving label. They are differences between two prefix counts,
so retiring labels common to the two answers leaves them unchanged.
After t rounds they are bounded by max(0,dᵢ−t).

A surviving old insider b at original position i did not nominate itself.
A cheaper exchange witnesses positive deficit just before b, at i−1.
A surviving old outsider x at position i has a dearer exchangeable
insider, witnessing positive deficit just after x, at i. In either
case the cheaper prefix cannot be saturated by the old basis because
the swap would increase its count. Each threshold has at most two
adjacent labels. Thus after the next round at most

    2 |{i : dᵢ > t}|

labels survive. Summing over t ≥ 0 gives at most 2A total input size
after the initial n. All the thresholds are used only in the proof.

## Consequences for the general problem

* An arbitrary basis whose deficit has **linear area** suffices. This
  includes bases disjoint from the optimum, such as the dearer member
  of every adjacent parallel pair. One changing round fixes that example.
* Unlike the [random freeze improvement](../sampling/RANDOM_MINOR.md), a single
  update uses no recursive optimum and decreases every positive deficit
  pointwise. The trade-off is additive progress.
* In the [two-basis reduction](../pivots/FLAT_PREFIX.md), let aᵢ and bᵢ be the
  prefix counts in the two colours. Their deficits are nonnegative
  and sum to 2r(Pᵢ) − i. Thus **either supplied basis** solves the
  bounded-excess case in expected linear comparisons. More generally
  a linear sum of prefix excesses suffices. We need no matching and
  no knowledge of the true order beyond the comparisons in the update.
  The remaining gap is between constant and εn maximum excess. Even
  tiny fixed ε permits quadratic area.

## Checks

[PrefixRepair.lean](../../LinearMatroid/PrefixRepair.lean) proves spanning
from the nomination witnesses, existence of a crossing from the row
hyperplanes and rank inequality, strict prefix gain from heaviest
representatives, and iteration of the deficit bound. The translation
to fundamental cocircuits, retirement accounting and invocation of
set extrema are written arguments. [scripts/check_prefix_repair.py](../../scripts/check_prefix_repair.py)
checks the update on all 368,640 ordered binary instances [I|A] for
three-by-three A and on 500 larger examples. It uses direct scans
rather than the comparison-efficient set extrema algorithm.

[Batch repair](../projections/BATCH_REPAIR.md) gives a t-unit update when the projected
answers overlap enough to make their union cheap to sort.
