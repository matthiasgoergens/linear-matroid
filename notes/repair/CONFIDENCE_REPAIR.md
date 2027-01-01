# Repair at the log loss of individual membership predictions

[Random linear targets](../prediction/LINEAR_TARGETS.md) use a different prediction problem for binary matroids in which any fixed advantage over fair bits suffices.

A single mistake count treats every label as equally uncertain.
Instead give each label x a forecast bit Bₓ and a probability qₓ
in (0,1/2] that this bit is wrong. No calibration or independence
is required. Use strict cheap-first order with public tie breaks.
Only weight comparisons count.

**Pointwise theorem.** Suppose each minor has an exact solver
using at most L expected comparisons per label, L ≥ 2. Write G
for the actual optimum. We can recover G exactly in expected

    O(n + L Σₓ lossₓ)

comparisons, where lossₓ is −log₂(1−qₓ) on a correct prediction and
−log₂ qₓ on a mistake. This holds separately on every order.
A zero forecast probability can be handled by clipping at 1/L,
with the usual infinite loss for an impossible outcome.

Under a known prior, use the more likely bit and its minority
probability. With pₓ the inclusion marginals, the expected cost is

    O(n + L Σₓ h₂(pₓ)).

The prior may be the posterior after an earlier experiment. The
guarantee uses marginal entropies. The joint entropy could be much
smaller. Separately, [counting bases](../sampling/BASIS_VOLUME.md)
gives an unconditional bound using the logarithm of the number of
bases, with the terminal rate needed only through the basis diameter.

For example, let n/L labels have fair bits and the rest have error
probability at most 1/L². The cost above is linear. Applying the
[uniform repair estimate](SAMPLE_POTENTIAL.md) to the total expected
number of errors alone would allow an extra log L factor.

## Release the least certain bits first

Use Dⱼ = 2^(2^j). Assign each label the least height j such that

    Dⱼ ≥ min(L, 1/qₓ).

Thus 1/Dⱼ ≤ 1/L + qₓ and 2^j ≤ 2 log₂(1/qₓ). The qₓ charge
is bounded by lossₓ even when the guess is correct.

Order the labels by increasing height. For a prefix P, solve the
minor obtained by contracting predicted winners outside P and
deleting predicted losers outside P. We want progressively longer
prefixes ending with E. Choose the batches **backwards**. Given
the current prefix of length m, let j be the height at position
ceil(m/2), numbering from one. The preceding prefix consists of
all labels of strictly smaller height. Repeat down to zero.

In forward order each step therefore has

* preceding length p ≤ m/2,
* first new height j strictly increasing between steps,
* m ≤ 2Nⱼ where Nⱼ is the total number of labels of height ≤ j.

Predict the old prefix by its actual previous solution, and the
newly freed labels by B. Repair this mask in the current minor at
height j using [four corners](REPAIR_FRONTIER.md#a-black-box-repair-calculation).
Even a batch spanning many heights uses just one repair.

## Why moving the answer is affordable

Forcing a mask on part of a matroid changes at most one remaining
bit per wrong forced bit. First force all correct bits, which
preserves the answer on the rest. Delete wrong losers, meaning
winners predicted out. Remaining old winners persist, so at most
the number deleted can join. Contract wrong winners, meaning losers
predicted in. Remaining winners can only disappear. Relative to the
answer just before contraction, the losses on unforced labels are
the rank contracted minus the number of current winners contracted,
at most the number of wrong winners originally forced. This proof
allows dependent contractions.

Let T be the number of original mistakes outside the preceding
prefix. In the current answer the number of newly released bits
disagreeing with B is at most T. Indeed, forcing the still later
bits changes at most their own original mistake count on the free
labels. Forcing just the new batch in this current minor gives
precisely the preceding minor, since the disjoint operations commute.
The earlier answer therefore differs on at most another T labels.
The mask fed to repair has at most 2T errors.

All scales below j are ≤ L. The four-corner estimate consequently
bounds the step by a constant times

    m + L m/Dⱼ + L 2^j T.

The lengths sum to at most 2n. The middle terms without L sum to at
most 2 Σⱼ Nⱼ/Dⱼ ≤ 4 Σₓ 1/D_{height(x)}, because successive scales
at least double. Each wrong bit of height h contributes to T only
at distinct j ≤ h, paying less than 2·2^h in the last sum without
L. This proves the claim. Neither the number of errors nor their
locations are needed to schedule the repairs.

[Lean](../../LinearMatroid/ConfidenceRepair.lean) checks the two
geometric sums, scale growth and the single-stage inequality from
the formal four-corner bill. The projection argument and algorithm
are written proofs. [Checks](../../scripts/check_confidence_repair.py)
compare all intermediate predictions with exact greedy on 42,240
binary and Vámos orders with random masks and heights.
