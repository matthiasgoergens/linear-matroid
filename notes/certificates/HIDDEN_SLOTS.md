# Trim assignments past hidden competitors

A row may have an arbitrarily long list of cheaper competitors ahead
of its assigned label. We can skip a shared set of such competitors
without knowing its members. The new feature over [transversal
nomination](TRANSVERSAL_NOMINATION.md) is a different capacity at
each sampled row. This lets us preserve the actual assignment edges
needed by [two-sided trimming](SWITCH_LISTS.md).

## A list lemma

Fix rows of eligible labels, a strict cheap-first order and public
positive integer budgets dᵢ of total D. Fix any subset of rows with
distinct eligible targets xᵢ. For analysis suppose each target has
fewer than dᵢ cheaper competitors outside some hidden set H. A target
may itself belong to H. No target or H is supplied.

Sample rows independently with probability p. Give sampled row i
exactly dᵢ identical positions. Compute the cheapest maximum set F
of labels matchable to the sampled positions. In each original row
list the first dᵢ labels **outside F**, or all if fewer remain.

**Lemma.** The expected number of target edges missing from these
lists is at most

    E|F| + E|F ∩ H|/p ≤ pD + |H|/p.

There is no bound on row lengths. Unpromised rows also participate
in the sample.

**Proof.** For any sample S write F(S) for its greedy set. Fix one
matching of it. Its restriction to the labels in each prefix
realises prefix rank.

If sampled row i misses xᵢ from F(S), all dᵢ positions are occupied
by strictly cheaper labels. Otherwise the matching on the strict
predecessors could be extended by xᵢ. At least one occupant lies
in H. Charging those occupants is injective across sampled misses.

Now suppose xᵢ is absent from F(S) and also misses its shortlist.
If i is unsampled, there are dᵢ distinct cheaper labels outside
F(S) eligible there. Adding the dᵢ positions raises rank on the
strict predecessors by the entire dᵢ, using those labels. Rank
through xᵢ cannot rise by more, so xᵢ is absent even from F(S ∪ {i}).
This last conclusion holds trivially when i was already sampled.

Thus a missing edge either costs a distinct member of F(S) or
satisfies an event independent of row i's coin, namely absence
from F(S ∪ {i}). Its probability is 1/p times the probability of
a sampled miss. Sum and use the injective charge. ∎

## Exact optimisation

Use n priced labels and D = O(n). Put H₀ = 1+log* n,
L = ⌈H₀ log₂(2H₀)⌉, P = ⌈L(1+log₂ L)⌉ and p = 1/P.
The pilot F costs expected O(n) comparisons. Its expected rank is
at most D/P. Apply [mask repair](../repair/SAMPLE_POTENTIAL.md)
from the empty mask to the sampled transversal matroid at cost
O(n + P rank) in conditional expectation. Use fresh randomness.
Learn all residual lists in expected O(n) comparisons by
[batch selection](../batches/BATCH_SELECTION.md). This is a single
batch even for very unequal budgets.

For an ordinary transversal matroid fix any optimal assignment.
If all but e of its assigned edges satisfy the list promise,
solve on just the retained edges using the [sparse solver](../adaptive-tests/ADAPTIVE_BALLS.md).
An omitted assigned edge costs at most two membership errors by
[trimming](SWITCH_LISTS.md#a-loss-of-one-per-omitted-assignment-edge).
For clarity, add back only omitted witness edges. This restores the
true optimum. Deleting the affected rows from both systems gives a
common greedy subset, since adding one row preserves winners and
adds at most one. Thus the bound holds even if trimming lowers rank.
Repair on the original instance. Total expected comparisons are

    O(n + P e + P² |H|).

This is linear with e = O(n/P) and |H| = O(n/P²). Neither quantity
needs to be known. For example with one private target per row
and a common cheaper pool of size ⌊n/P²⌋ eligible everywhere,
any full assignment uses at most that many pool edges. Constant
unfiltered lists can miss nearly every private target.

## Arbitrary matroids

Use the [fundamental assignment](SLOT_LISTS.md) at any reference
basis. Keep all fallbacks. Run the list lemma on real items for
each job, and separately on neighbouring fallbacks for each real
item, dearest first. Retain the union. In the untrimmed assignment
optimum fix a matching. Each real switch has distinct endpoints on
both shores. Suppose all but e switches meet **either** promise
with hidden sets of total size h. Allocate each promised switch to
one successful direction before sampling. Applying the lemma twice
and adding the [component loss](../adaptive-tests/SLOT_PACKING.md)
Δ gives exact expected cost

    O(n + P(e + Δ) + P² h).

This extends the shortlist criterion to long prefixes hidden by a
shared set. One may keep the ordinary shortlists too. The unresolved
problem is finding a reference and budgets giving sufficiently small
charges on every order.

[Lean](../../LinearMatroid/HiddenSlots.lean) checks the rank implication
and the sampling inequality from the two pointwise charges for
reciprocal integer rates. The matching and solver steps are written
proofs. A [regression](../../scripts/check_hidden_slots.py) tests
128,000 hidden-set and sample patterns at p = 1/2.

## Improving the blocker allowance by following collisions

For **unit lists** fix any integer t ≥ 1 and take a = ⌈P^(1/t)⌉.
The exact bound improves to

    O_t(n + P(e + Δ + a h)).

In particular for any fixed ε > 0 one can allow h = O(n/P^(1+ε))
if e + Δ = O(n/P). Run the following schedule separately in each
direction. In that direction all rows without promised targets count
as exceptions. For a one-sided full assignment there are just e of
them. For two-sided switches this variant therefore needs a separate
exception count per side, including unused rows. Alternatively
restrict each schedule to a supplied row subset with few exceptions.
Use the sum of those counts plus uncovered switches as e.

Initially all rows are active and no labels removed. For t rounds
use rates a^(−t), a^(1−t), …, 1/a. On active rows and remaining
labels compute a fresh sampled F, remove its labels permanently and
ask for the cheapest remaining label in each active row. Retain
those edges. Keep a row active only if its answer is nonempty and
another active row gave the same answer.

Let b be the number of initial exceptions plus the cumulative number
of removed labels, including this round. At most b rows are exceptional
or have lost their targets. Among the rest, each wrong answer is a
blocker in H and the expected number of wrong rows is at most h/p
by the sampled-miss proof, conditioned on the history. Here the
targets removed in this round are already counted in b. In a group
of equal answers at most one row is correct, since targets are
distinct. Thus the expected number m of rows still active satisfies

    m ≤ 2(E b + h/p).

In the first round E b ≤ e + O(n/P). At the next rate q = ap ≤ 1,
the expected increment in b is at most qm ≤ 2 E b + 2a h.
Throughout these fixed t rounds E b = O_t(e + n/P + a h).
The final m obeys the same bound. A row retired with a wrong unique
answer and surviving target costs a distinct blocker in that round,
at most h per round. An empty row has no surviving target. Thus all
omissions together have expected count O_t(e + n/P + a h).
Each pilot incurs expected O(n + P E|F|) comparisons, all retained
edges together number O_t(n), and the same repair finishes the proof.

The [Lean file](../../LinearMatroid/HiddenSlots.lean) also checks
the collision count and one step of the expected recurrence.

[Collision lists](COLLISION_LISTS.md) extend the schedule to bounded
clean load and bound the total pilot volume independently of the
number of rounds.
