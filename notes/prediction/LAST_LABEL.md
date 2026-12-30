# Leave the last label for a comparison

[Trimming after the pilot](TRIM_SPLIT.md) handles approximate splits when a suitable retained flat has a short description.

We can test a larger menu of splits when one of them is exactly
tight. The trick is to sample all but one label of many certificates.
The choice of which label to leave out can change during sampling.
A matching argument handles arbitrary overlap.

## The result

Fix a matroid on n labels and any strict cheap-first order, with
greedy answer G. A proposal X has deficit d = r(X) − |G ∩ X|.
Suppose one of m proposals has d = 0. The proposals may depend on
prior comparisons. Draw fresh randomness after fixing the menu.

As in [circuit peeling](PEEL_SAMPLE.md), assume uniform bounds

    t_c(M/X) ≤ u,      t_a((M|X)*) ≤ v,

where t_b is the maximum nullity of a restriction with no circuit
of size ≤ b. For positive integers a,c and 0 < p ≤ 1 put
s = p^c, w = p^(a−1). We can choose a proposal with

    E d(chosen) ≤ u + 2v/s + 6 ln(2m)/(sw)                       (1)

using O(n + a p n log(2n)) expected comparisons. The menu size
affects accuracy alone. We can interchange the sides by duality.

For fixed a,c take p = 1/ceil(log₂(2n)). The logarithmic menu penalty
saves a factor of 1/p over [sorting a sample alone](PEEL_SAMPLE.md).
For a = c = 1 and u = v = 0 this includes menus of bases, recovering
the scale of the [basis threshold test](THRESHOLD_LIST.md).
The earlier sample-only estimate still works with no exact proposal.

After choosing, peeling the two local problems with the actual prices
gives a mask with at most u+v+2d errors. For example, write
D = b(1+log₂ b), b = 1+log₂(1+log₂ n). An O(n/D) right side in
(1) suffices for [one exact repair](../repair/REPAIR_FRONTIER.md)
in expected linear comparisons for fixed a,c. No universal menu of
this quality is known here.

## Rematching the missing labels

Let f be a nonnegative integer set function, monotone with increments
at most one. Give it h witnesses Wᵢ of size ≤ a such that on **every**
set T, f(T) is at least the number of witnesses contained in T.
Form S by taking the union of a−1 independent Bernoulli p samples.
Define V to be infinity when f(S)>0 and otherwise the number of
labels x outside S for which f(S+x)>0. Then

    V ≥st Binomial(h,p^(a−1)).                                  (2)

Start with all witnesses active. Whenever f on the current union is
zero, each subfamily J has at least |J| different missing labels
in its union. Adding those labels raises f by at least |J|.
Hall's theorem matches the active witnesses to distinct missing
labels. Choose this matching **before** revealing the next sample.
Retain just the witnesses whose matched labels are sampled. These
are independent p trials given the past, and every retained witness
has lost at least one missing label.

If f becomes positive, continue the count with independent dummy
trials. The final count is binomial by repeated thinning. On a path
with f(S)=0 every survivor has at most one missing label. Hall gives
one each, all different, and adding any one completes a witness.
This proves (2), including a = 1 with no rounds. The analyst uses
these matchings. The algorithm only needs S.

For disjoint a-element witnesses and f counting intact witnesses,
the expected number missing exactly one is h a (1−P) P^(a−1)
where P = 1−(1−p)^(a−1). For fixed a ≥ 2 even one such witness
shows the power of p in (2) cannot generally be lowered for this
experiment. The constants may admit improvement.

## Applying the experiment to a split

Sort a common sample made from max(1,a−1) independent rounds.
Keep the round masks. For each proposal use just the first round
on Y = E − X, and the union of the first a−1 rounds on X.
Call this proposal's sample S. Its two parts are independent.
Some labels in the sorted list may thus be outside S.

Compute z(S), the deficit on S after contracting X − S and deleting
Y − S. First consider deleting unsampled Y alone. The intermediate
deficit j dominates Binomial((d−u)₊,s) by [peeling](PEEL_SAMPLE.md).
Condition on that Y sample. As a function of retained X, z is
monotone with unit-bounded increments by the one-element update.
The left peeling argument supplies at least (j−v)₊ witnesses of size
at most a, simultaneously valid on all retained subsets of X.
Indeed the outside winners of the reversed dual have nullity j
in (M|X)*. Peel there, using the recorded circuits as witnesses.

Discard proposals with z(S)>0. For a survivor let V count x in X − S
with z(S+x)>0. Set V to infinity on discarded proposals.
Equation (2) and composition give

    E 2^(−V) ≤ (1−w/2)^(−v) (1−sw/2)^((d−u)₊)
             ≤ exp(wv − sw(d−u)/2).                             (3)

A tight proposal always survives and has no violations, since the
sample deficit never exceeds the original one.

## One comparison for many proposals

For x in X − S, insert x hypothetically into the sorted S at every
slot. The violating slots are a final segment. In the fixed minor on
S+x, moving x earlier cannot decrease the number of X winners.
An adjacent swap can only change the two swapped decisions. Their
total is fixed and the earlier x faces fewer predecessors. Thus each
proposal has one threshold, with a violation exactly when x is
dearer. Use extreme sentinels for always and never, including never
for ineligible x. All thresholds lie in the one common sorted list
or are sentinels, even though S varies.

Put H = ln(2m) and τ = H/n. When τ ≥ 1 any proposal suffices for
(1). Otherwise repeat n rounds, saving the current uniform live
distribution before drawing a fresh uniform label x each round.

* In increasing threshold order take a prefix of ceil(τ times the
  round's starting live count) proposals. If too few remain, stop.
* Compare x with the last threshold. If dearer, discard the prefix
  and repeat on the suffix with the same prefix size. Otherwise stop.

No tight proposal is lost. Each discard decreases log live count by
at least τ, so there are at most ln(m)/τ successful tests and at most
n others. At termination fewer than τ times the starting count still
violate at that x. The sum over rounds of discarded fractions is at
most ln m. Choose a uniform saved round and then a uniform proposal I
from that round. Averaging over x gives E V(I) ≤ nτ + ln m ≤ 2H.

Finally sum (3) after multiplying by exp(sw(d−u)/2 − wv) for each
proposal. Keeping even a data-dependent term gives expectation at
most m. Jensen yields

    sw(E d(I)−u)/2 ≤ wv + ln m + (ln 2) E V(I) ≤ wv + 3H.

This accounts for selection bias without assuming independent tests.

## Verification scope

[Lean](../../LinearMatroid/LastLabel.lean) checks the Hall inequality,
the final single-label implication and adjacent-swap monotonicity.
The matching theorem application, probabilistic coupling and menu
analysis are written proofs. The [checker](../../scripts/check_last_label.py)
enumerates small witness families using their least monotone unit-step
extension, and runs the threshold procedure on binary and Vámos menus.
