# Pay for each shared blocker once

[Hidden competitors](HIDDEN_SLOTS.md) treated one choice per row by
following collisions. Two changes let us handle longer lists and
arbitrarily many rounds with a uniform constant. Keep the retired
lists in every frequency count. Charge an unresolved row to a
blocker actually removed in the current sample.

## A noisy list problem

There are n keys, O(n) rows of eligible keys and a strict cheap-first
order. Row i wants dᵢ entries, 1 ≤ dᵢ ≤ d. Fix constants d and b.
For analysis only delete a hidden set H of h keys, and call the
first dᵢ remaining entries of each row its clean list. Allow e
exceptional rows. Across all other clean lists each key occurs at
most b times. We can pad short rows with dᵢ private last keys,
discarding these in the output. Include the padding in the O(n)
size accounting. No occurrence condition applies to H or to keys
later than the clean lists.

Write L = ⌈(1+log* n) log₂(2(1+log* n))⌉ and P = ⌈L(1+log₂ L)⌉.
Choose an integer a ≥ 2. Let t be the least positive integer with
a^t ≥ P. Use rates

    p₁ = a^(−t), …, p_t = 1/a.

**Theorem.** We can return lists, with abstentions counted as errors,
making an expected O(n/P + e + a h) row errors. Let V be the expected
sum, over rounds, of the number of distinct remaining keys incident
to active rows at the start of the round. Expected comparisons are

    O(V + n + P(e + a h)).

Constants are independent of a and t. Neither H nor the exceptions
are given. In particular the following regimes are available.

* For any fixed T ≥ 1 and a = max(2,⌈P^(1/T)⌉), t ≤ T and
  V = O_T(n). This gives
  linear comparisons and O(n/P) errors for h = O(n/P^(1+1/T))
  and e = O(n/P), now for bounded lists of bounded clean load.
* With a = 2 and t = max(1,⌈log₂ P⌉), the full scale h+e = O(n/P)
  suffices if V = O(n). In general V can cost O(n log(2P)).
  Only the repeated key scans in this bound need that factor.
* We can replace the number of keys in V by the number of
  **distinct eligibility patterns** at each round, even when
  all n keys remain eligible. See the compression proof below.

## Algorithm

Start with all rows active, no retired lists and no removed keys.
In round j sample the active rows independently at rate pⱼ. Give
each sampled row i exactly dᵢ positions and compute the greedy set
Fⱼ matchable to the sampled positions on the remaining keys.
Permanently remove Fⱼ. Ask for the first dᵢ surviving keys in each
active row, or all if fewer remain.

Count frequencies in the **union of the current and retired lists**,
counting incidences. Retire every active row with no listed key of
frequency greater than 2b. Save its current list permanently. Discard
the other current lists. After the final round abstain on all still
active rows. Empty samples and empty lists are permitted.

## Three charges

Call a row damaged if exceptional or if any clean entry has been
removed so far. After round j there are at most

    Bⱼ = e + b Σ_{i≤j} |Fᵢ|

damaged rows, including retired ones. In an undamaged row the current
list agrees with its clean list unless it contains a blocker.
This also holds for a previously saved list in a still undamaged row.

**Retired rows.** Every key occurs in at most 2b saved lists. Once
the count reaches 2b no further list containing that key can retire.
More precisely, a simultaneous increase fits because the test
includes the entire proposed batch. Thus at most 2bh retired lists
meet H, over the whole run.

**Surviving blockers.** Let Zⱼ count active rows undamaged after
the sample whose current list meets H. Then

    pⱼ E Zⱼ ≤ E |Fⱼ ∩ H|.                                      (1)

Condition on the past. Take as target the last clean entry of each
currently undamaged row. These targets may repeat. A row counted
in Zⱼ has all clean entries still present, yet its target is missing
from the current list. By the [sample insertion proof](HIDDEN_SLOTS.md#a-list-lemma)
the target stays out of the pilot answer even with this row added.
Indeed dᵢ earlier unused keys can fill the additional positions.
This latter miss ignores the row's coin. In the sampled case all
dᵢ positions must be occupied by earlier keys, including a blocker.
One common matching charges distinct blockers to all such sampled
misses. This step needs no distinctness of targets, since we never
charge targets present in the pilot here. Average over the history.

**Collisions.** Let mⱼ be the number of active rows entering round j.
In the combined list count, any nonblocker of frequency f > 2b
has at least f−b > f/2 occurrences in damaged rows. Indeed an
undamaged list may contain blockers but its other entries are a
subset of its clean list. Summing, at most 2d Bⱼ incidences touch
such high-frequency nonblockers. Every continuing row either meets
one of them, is damaged, or contributes to Zⱼ. Hence

    m_{j+1} ≤ (2d+1) Bⱼ + Zⱼ.                                  (2)

## Why the bound does not grow with the number of rounds

Write fⱼ = E|Fⱼ|, uⱼ = E|Fⱼ ∩ H| and xⱼ = E Bⱼ.
The pilot rank is at most its number of positions. We have
f₁ = O(n/P), and for j < t,

    f_{j+1} ≤ d p_{j+1} E m_{j+1}
            ≤ d(2d+1) p_{j+1} xⱼ + d a uⱼ,
    x_{j+1} ≤ (1 + bd(2d+1) p_{j+1}) xⱼ + bd a uⱼ.

The product of growth factors is at most exp(bd(2d+1)), since
Σ pⱼ ≤ 1. Crucially Σ uⱼ ≤ h by permanent removal. Thus both x_t
and total expected pilot rank are O(R), where R = n/P + e + a h.
Equations (1) and (2) leave O(R) rows after the final round.
Adding the retired errors gives the claim. Also Σ E mⱼ = O(n + PR),
since Σ pⱼ E mⱼ = O(n/P + R) by the very same upper bounds
before multiplying by d, and p₂ ≥ 1/P whenever a second round is needed.

On v incident keys the pilot costs expected O(v + P |Fⱼ|) conditional
on the sample by [repair from empty](../repair/SAMPLE_POTENTIAL.md).
The list query costs O(v + mⱼ) by [batch selection](../batches/BATCH_SELECTION.md).
The mⱼ term also covers private padding.

## Compressing the scans

For each remaining key take the set of active rows it can serve.
Group equal nonempty sets into classes. Use only the d cheapest
keys per class (all if fewer) **in both the pilot and current lists**.
For the current lists exclude Fⱼ without refilling any class.
After saving lists, discard all classes hit by Fⱼ. At the next
round coarsen the remaining classes, dropping empty eligibility.
No key can return. Computing the first representatives costs O(n)
comparisons by selection. At a merge the d cheapest of the union
are among the old representatives, so all further merges cost
O_d(n) in total by charging each binary merge to the disappearing
class. Only these representatives enter the scans.

Two details justify the same proof with V counting nonempty classes.

* When discarding a class mark every still active row with a clean
  entry in that class damaged, even if the entry was not retained.
  The cheapest nonblocker in the class appears in every such clean
  list, so at most b nonexceptional rows are marked. This preserves
  the Bⱼ bound. A retired list is judged at its retirement.
* In an undamaged row each clean entry is still represented or has
  d cheaper eligible representatives in its class. This remains
  true through merges. No representative from such a class was
  removed by the current pilot. Thus the output for this row is
  no later than its clean cutoff and all its nonblockers are clean.

For clarity, here is (1) without assuming the cutoff itself survives
compression. In a row counted by Zⱼ there are dᵢ unused eligible
representatives **strictly before** its clean cutoff. If the cutoff
is represented this follows since it is pushed out of the list.
If it was suppressed there are d cheaper representatives. For an
unsampled row, inserting its positions increases the matching rank
on that strict prefix by dᵢ. Every matching of the new greedy set
must therefore fill all the new positions on that prefix. For an
already sampled row, any position free on that prefix could instead
take one of the unused representatives, contradicting maximality.
In either case the event that all these positions are filled on the
prefix in the canonical matching with the row inserted is independent
of its sampling coin. Among the dᵢ occupants at least one is a blocker.
This proves the same charge, even for repeated cutoffs.

The compression also permits each key's eligibility to be the union
of at most C public sets for a constant C. Treat each such set as a
separate occurrence, coarsening equal sets on the active rows.
Retain the d cheapest **distinct** keys per class. Give each key
the union of its retained incidences and capacity one in the pilot.
Discard all classes containing any pilot key, including classes
where that key was suppressed, at most C per pilot key. A clean
entry in a row is damaged only via a discarded occurrence serving
that row. The cheapest nonblocker argument applies within each
occurrence class, so replace b by Cb in Bⱼ. Finite bookkeeping
of hidden memberships is free. This extension can reduce the
pattern count from quadratic to linear for keys indexed by pairs
of eligibility sets.

## A sufficient condition for cheap scans

For a = 2 suppose h+e = O(n/P). Then E mⱼ = O(n/2^(j−1)) by (1)
and (2). If every subset of s rows that can remain active has at
most C n (s/n)^α distinct nonempty eligibility patterns for fixed 0 < α ≤ 1, Jensen's
inequality gives V = O(n). It suffices to test possible continuing
sets after the first round. Arbitrary large unrelated row families
may have already retired. More generally a random pilot history
only needs the corresponding expected neighbourhood bound.

For example, if the eligibility sets are a union of a fixed number
of laminar families, their traces on s rows remain laminar in each
family, giving at most 2s nonempty traces per family. A key may
use a constant number of these sets. No nesting between the
families is required.

## Using the lists

For a transversal optimum ask that some fixed witness assignment
uses clean entries except on e rows, counting any other exceptions
in e as well. The sparse list graph then misses O(R) assigned edges
in expectation. [Sparse solving](../adaptive-tests/ADAPTIVE_BALLS.md),
[edge trimming](SWITCH_LISTS.md#a-loss-of-one-per-omitted-assignment-edge)
and repair give the exact optimum within the same comparison budget.

At an arbitrary reference basis of an arbitrary matroid use the
[fundamental matching](SLOT_LISTS.md), keeping fallbacks. Apply this
lemma on either or both shores with public row subsets. Charge
uncovered switches to e and the component rank loss Δ separately.
The exact expected cost is O(V + n + P(e + a h + Δ)) with aggregate
budgets. For unit lists on rows that include their own fallback there is a simpler
alternative that avoids Δ. Assume the reference basis avoids H
and all but e clean minima are distinct. In M with H deleted each
clean minimum wins by the fundamental cocircuit test. Thus the
set of clean minima has size at least rank(M)−e and loses at most
h members when H returns. Substituting returned lists for clean
lists changes the union by at most twice the number of row errors.
Repair directly in M. This argument needs no assignment witness. The promise
is sufficient and no construction achieving it universally is known.

[Lean](../../LinearMatroid/CollisionLists.lean) checks the overload
count, cumulative retirement capacity and recurrence unrolling.
[HiddenSlots](../../LinearMatroid/HiddenSlots.lean) checks the rank
and sampling implications. The matching and complexity arguments
are written proofs. A [regression](../../scripts/check_collision_lists.py)
enumerates every fresh fair sample at reached states with budgets
one through three and tests the conditional and pathwise charges,
including 160,788 transitions across compressed and ordinary scans.
The multiple-occurrence extension is a written proof.

[Sampling both sides](DOUBLE_SAMPLE.md) removes the pattern assumption
for up to n/√P unresolved requests and handles arbitrary bounded-rank
matroid rows.
