# Choosing guards after seeing the disagreements

[Sampling whole keys](KEY_DONORS.md) reduces the error term for one-sided overlapping cutoffs to O(e H^(1+η)) by protecting donors across repeated labels.

In [paired delay](PAIRED_DELAY.md) the unresolved keys are paid for
by the disagreements on a small random sample. Can we see those
disagreements, choose where to spend comparisons, and apply the same
estimate to the disagreements left over?

**Yes, with a fresh supplement and a charge for the choice.** The
charge can depend just on the possible choices *inside the combined
sample*. In particular we can select a representative from each
block of the pilot after looking at both answers. There is no need
to sort the representatives or rerun the pilot to measure progress.

## Why a correction is needed

Take the direct sum of m/2 private pairs of rank one, one key per
label. Initially nothing is known. Draw a pilot S at rate p. Compare
the two members of each pair touched by S. Every pilot key is now
settled. Every key in an untouched pair still has opposite early
and late answers when tested by insertion. Thus the observed count
is zero and the expected unresolved count is m(1−p)². Even adding
a fresh supplement cannot remove the need to charge for adaptation.
An untouched pair missing both rounds remains unresolved.

This example would be easy to finish by comparing all pairs. It
isolates a statistical mistake in the proof of a reduction.

## A bound for adaptive preparation

Fix the actual input and all independent algorithmic random tapes.
Draw S independently at rate 0 < p < 1/2. Use it any way you like,
including solving its two placements. Choose an update a, specifying
a strengthened order R and a set A of compulsory keys. For a fixed
update let U_a(B) be the keys whose own bundles show any discrepancy
under the two insertion tests on A ∪ B with this R. Two facts hold:

* Adding keys to B can only shrink U_a(B). The late prefix grows
  and the early prefix shrinks, so the two bits move towards one
  another by diminishing returns.
* Flipping i in B has no effect on membership of i in U_a(B).

These facts concern a **fixed** update. Write

    Z = |S ∩ U_a(S)|

for the pilot disagreements after the choice, including compulsory
keys. It suffices to bound Z mathematically.

Now independently include each key outside S with probability
q = p/(1−p) to get V. Put T = S ∪ V. Given T, S is a fair subset
of T. Suppose that for each fixed T all possible masks

    T ∩ U_{a(S)}(T),   S ⊆ T

belong to a menu of size at most 2^h(T). Use integer h(T) ≥ 0.
The menu need never be computed. Then

    q E |U_a(T)| ≤ 4 E Z + 2 E h(T) + 3.                       (1)

This holds even if the algorithm knows every comparison on S.
Comparison costs for acquiring information still apply. The update
used in the bound can ignore extra learned comparisons, since more
known relations can only shrink the ambiguity for the actual input.

### Proof

Condition on T. For a fixed menu mask of size j let z count its
pilot hits and u = j−z its fresh hits. Then

    E[3^u | T] = 2^j.

Write h = h(T). The elementary inequality

    2^(j+h) (j−4z−2h−2)₊ ≤ 3^u

follows for positive excess k by substituting u = 3z+2h+2+k
and using 16 ≤ 27, 8 ≤ 9 and k·2^(k+2) ≤ 3^(k+2).
Thus the expected positive excess for this mask is at most 2^(−h).
The chosen mask's excess is bounded by the sum of all excesses.
Its z is at most Z by monotonicity. Hence

    E |T ∩ U_a(T)| ≤ 4 E Z + 2 E h(T) + 3.

Finally condition on S instead. The choice is now fixed. Each
nonpilot key is in V independently of its own final test result.
The pilot keys are always present, so

    E[|T ∩ U_a(T)| | S]
      = q E[|U_a(T)| | S] + (1−q) E[|S ∩ U_a(T)| | S].

This proves (1). The two different conditionings are essential.
In particular the mask in the fair split calculation is evaluated
on the union, even though we pay for errors measured on the pilot.

## Picking the next comparisons

Suppose each of g public blocks names at most one key of S touching
the block. Allow any fixed constant number of flags per block. The
representatives and flags specify how to strengthen R and choose A.
For example, compare a named key to all members of its block, or
activate its whole downset. The rule may inspect the actual input
through comparisons, provided that for fixed representatives, flags,
input and tape its resulting update is fixed. The selection of the
representatives can depend arbitrarily on both pilot solutions.

If block i touches tᵢ distinct keys of T, we can take

    h(T) ≤ 1 + O(g) + Σᵢ log₂(1+tᵢ).

For I incidences of distinct keys with blocks, concavity gives

    E h(T) ≤ 1 + O(g) + g log₂(1 + 2p I/g).

Use zero for the last term when g = 0. For bounded label incidence
I ≤ dn even with repeated keys. Thus with b = N/m, N ≥ n, a
budget g log₂(2+b) = o(m) suffices to make this charge negligible
for fixed p. This counts the choice only. Comparing a representative
to every label separately can exceed the local comparison budget.

Another option is to name an unordered set of at most k pilot keys
and run a fixed procedure on them. For k ≥ 1 the menu size is at
most the number of subsets of T of size at most k, at most
binomial(|T|+k,k) by padding with dummy keys. This gives expected
description cost O(k log₂(2+pm/k)). The order of naming must play
no role in the update for this count to apply.

## How to use this in the recursion

Allow two pilot calls, then two calls on T ∪ A, then the usual
last call on U_a(T). Use the [occurrence filters](PAIRED_DELAY.md#recovering-the-tests-from-l-and-e)
only on the final pair. Conditional on S, S ∪ A is compulsory
and every remaining key is sampled at rate q. The filter cost is
therefore still expected O(m log₂(2+n/(qm))). Comparisons inside
all calls can be logged for the last call.

For example fix 0 < σ < 1, choose λ so 5λ^σ ≤ 1/2, and set
p = λ/8. It suffices at every required regrouping to have

    E |A| ≤ λm/4,    4 E Z + 2 E h(T) + 3 ≤ qλm/2,

with expected local work O(m (N/m)^(1−σ)) in comparisons.
Use the initial R and no compulsory keys for the pilot. For
m ≥ 2/λ each of the five children then has expected size at most
λm, including a possible extra bucket. Smaller calls sort directly.
The same concave potential argument gives O(N) expected comparisons.

This changes what we have to construct. We can now look for cheap
updates that work on the **observed disputes**, with a bound on
the number of possible updates. The pilot can guide the search.
We still lack such a rule for arbitrary matroids. Even for overlapping
cutoffs the representative count alone does not show that choosing
one guard per block reduces Z enough.

## Formal scope

[AdaptiveDelay.lean](../../LinearMatroid/AdaptiveDelay.lean)
proves monotonicity of bundle ambiguity, the integer inequality,
the fair split moment and the adaptive menu bound on total positive
excess. [PairedDelay.lean](../../LinearMatroid/PairedDelay.lean)
proves own-coin invariance. The biased sampling calculation, menu
estimates and recursive comparison bound are written arguments.
