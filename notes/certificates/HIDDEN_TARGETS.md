# Testing a menu when the useful rows are hidden

[Choosing a reference basis](CAPACITY_MENU.md) from exp(O(n/log n))
candidates costs expected linear comparisons. We pay for each outsider
with more than two improving exchanges at the best basis, plus εn.

On a matroid partitioned into two bases, can we find a useful
reference basis without having to name it outright? The earlier
[blocker menu](BLOCKER_MENU.md) test allowed exponentially many
candidates but charged for improving exchanges at **all designated
rows**. Here even the useful rows can be unknown.

## Sufficient condition for the linear comparison conjecture

Write n = 2q and ℓ = ceil(log₂ n). Fix constants α > 0 and B,C ≥ 0.
On every input of two supplied bases, prepare a menu of at most
exp(Bn/ℓ) reference bases in expected O(n) comparisons. Suppose
one basis has **at least αn members with at most C improving
exchanges each**. All its other members can have arbitrarily many.
We can even ignore a common hidden set of Cn/ℓ competitors in
counting the exchanges. Then exact minimum basis optimisation on
arbitrary matroids takes expected O(n) comparisons on every order.

This is conditional. We have no universal construction of the menu.
One can afford to describe the basis with O(n/log n) bits, but
specifying which constant fraction of its members works could cost
Θ(n) additional bits. We never send that subset.

In fact a plan can specify at most one row per label x. The row Dₓ
contains x and its complement is a flat. For a basis take the
fundamental cocircuit at x. A competitor is a y in Dₓ cheaper than
x, using a strict order throughout. The same proof works with these
general plans. To use both polarities choose one uniformly first,
reversing weights in the dual. A constant chance of the promise
only changes constants in the final reduction.

## The sample test

Take k independent uniform draws with replacement from the n labels
and sort them. We use k = ceil(Kn/ℓ) for any sufficiently large
constant K. Treat small n separately by sorting. For each plan we
consider **every subset of the sampled labels** that have rows in
the plan. Call this the mask. Require it to cover at least k/a
draws counting repetitions, with a a fixed positive integer such
that 2/a ≤ α. Define v as the size of the union of the cheaper
competitors of those masked labels. This counts distinct keys even
when one key spoils many rows.

On the stated promise, with probability tending to one the good
rows occur at least k/a times by the binomial tail bound. Mask
exactly their sampled members. They have v ≤ Ck + Cn/ℓ ≤ 2Ck for
K ≥ 1. Thus the following **weaker promise** suffices. For constants
a,B,c,ρ > 0 with a integral and ρ ≤ 1, assume

* the menu is fixed before the draws and has size at most exp(Bk),
* with probability at least ρ there exists some plan and mask with
  v ≤ ck.

Here k tends to infinity and is O(n/ℓ). The plan, the good labels
and the cheap competitors can all depend on the sample. We allow
arbitrary public preparation before drawing it. The probability
can include preparation coins. Only the size cap is pointwise.

### Finding a plan

Use all pairs of plans and eligible masks as experts. There are
at most exp((B+1)k) of them. For each label y an expert sets a
threshold equal to the **dearest masked target x with y in Dₓ**.
Use a dummy below all keys when there is none. The sample order
determines the thresholds and their relative order. The number of
labels y strictly cheaper than their threshold is exactly v.

Run the [weighted threshold scan](BLOCKER_MENU.md#1-learn-a-plan-with-few-sampled-violations)
on the experts, reversing the threshold direction. With equal
initial weights repeat n times, saving the normalised distribution
before choosing an independent uniform y. In descending threshold
order probe cumulative masses τ,2τ,4τ,… capped at one, where
τ = k/n. At each probe compare y with the threshold at which
that mass is reached. Stop on failure or after testing one. Halve
the weights in the largest successful prefix once. If it has mass
r, the violating mass is at most 2r+τ and the comparison count at
most 1+r/τ. Return an expert drawn from a uniform saved distribution.

Condition on any sample with a good expert. Each update multiplies
total weight by 1−r/2. A fixed good expert suffers at most ck
halvings in expectation since it is only penalised at violations.
Comparing its final weight to the total yields

    E Σr ≤ 2(B+1+c)k,
    E v_returned ≤ A k,          A = 4(B+1+c)+1,
    E probes ≤ (1+2(B+1+c))n.

The middle inequality uses saving before drawing y. Cap the probe
count at eight times this last bound and abstain on timeout or an
empty expert set. Conditional on any good sample, except with
probability at most 1/4, we finish with v ≤ 8Ak. The algorithm
never computes v. The cap ensures linear cost even on bad samples.

## Why allowing every mask is safe

Fix an integer d > 16aA. Fix an arbitrarily small constant η > 0
**after** choosing d. Put t = 2^(2a(b+1)) where b is an integer
with b ≥ B/ln 2 + 2. Write β = 1/t.

Call a plan poor if, for every set H of at most ηn keys, fewer
than βn targets have fewer than d cheaper competitors outside H.
For sufficiently large n, kd ≤ ηn. We claim that with probability
at least 1−2^(−k) no poor plan has any eligible mask scoring ≤ 8Ak.

For a fixed poor plan scan the draws. Keep a set H initially empty.
For a target with at least d cheaper competitors outside H, reserve
any d of them and add them to H. Otherwise mark the draw spoiled.
For a draw with no row use the following convention. **Give every
absent target an artificial bundle of d fresh dummy keys**, disjoint
from all real keys and from every other bundle. It is never eligible
for the mask. Thus only actual targets with few competitors can spoil
a draw. Equivalently simply ignore absences in this scan.

The probability of spoiling the next draw given the past is at
most β. This uses only the original plan and the bound on H, with
no assumption about the learner's mask. With Z the spoiled count,
successive conditioning gives E t^Z ≤ 2^k. All bundles on unspoiled
masked draws are disjoint subsets of the counted union. Consequently

    v ≥ d(k/a − Z).

A low-scoring mask requires Z ≥ k/(2a). Its existence therefore has
probability at most 2^k / t^(k/(2a)) ≤ 2^(−2k) exp(−Bk).
A union bound over plans suffices. There is no union bound over
masks. The proof works for arbitrary bipartite incidence graphs,
and repeated draws cause no problem since each reservation is fresh.

## Recovering useful comparisons

With probability at least 3ρ/4 − 2^(−k) we selected a plan having
at least βn short rows after removing some unknown H of size ≤ ηn.
Forget the sample and mask entirely. Use the chosen plan on **all**
its rows. No identification of H or of its short rows is needed.

Apply [bundled transversal sampling](BLOCKER_MENU.md#3-remove-hidden-blockers-with-one-solve)
and [the score calculation](BLOCKER_MENU.md#4-turn-the-selected-plan-into-progress).
For clarity, take γ = ρβ/2. For large n the expected number of
short rows on success, counted as zero otherwise, is at least γn.
Choose j ≥ 2000·97^d/γ and sample each row at rate u = 1/(2dj²),
with d slots per sampled row. Set η ≤ γu/16 above. The matching
basis F of the sampled slots has expected size at most q/j².
In expectation at most ηn/u short rows still have d cheaper keys
outside F. Suspend F and nominate minima on the rest for d rounds.
The best wave has expected noisy score at least (γ/97^d)q, and
the matching solve uses expected child size at most 3q/j. On
abstention take empty predictions. These are exactly the budgets
for [noisy prediction and repair](NOISY.md) with the auxiliary
solve charged as in BLOCKER_MENU. The conclusion concerns expected
weight comparisons only.

## A question about choosing bases

A sufficient condition needs no explicit list. Construct a distribution
on bases before sampling. If, with constant probability over the
sorted sample, mass at least exp(−Bk) has some eligible mask with
v ≤ ck, draw ceil(exp(Bk)) independent bases **before** sampling.
The good event retains at least a 1−1/e fraction of its probability.
The order of independent draws can be reversed in the analysis.
The extra computation is free. This asks only for the mass of bases
fitting part of one small sample. The actual optimum need have no
mass at all.

[HiddenTargets.lean](../../LinearMatroid/HiddenTargets.lean) proves the
adaptive moment estimate, mask coverage inequality and finite tail
bound 2^(−bk) for one plan, conditional on the one-step bound
and the fresh bundle sizes. The incidence construction, weighted
scan and recursive application are written proofs.

[Exhaustive checks](../../scripts/check_hidden_targets.py) test repeated draws,
threshold counts and fresh bundle coverage for every four-label
cheaper-neighbour system with optional absent targets. The
[weighted scan checks](../../scripts/check_menu_scan.py) cover the probe rule.
