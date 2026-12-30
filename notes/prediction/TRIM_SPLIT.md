# Correcting an approximate split after the first sample

[A round lower bound](../lower-bounds/SHELL_ROUNDS.md#consequence-for-preparing-splits) rules out preparing these menus in constantly many linear batches in general.

The [last-label test](LAST_LABEL.md) needs an exactly tight proposal.
We can make one from an approximate proposal by guessing **a flat
on just one side**. The key is when to remove the other labels.
A wrong guess costs at most its rank drop even if it removes many
labels. Sampling the other side first preserves its circuit bound.

## A comparison bound

Let G be greedy in a fixed strict cheap-first order. Give m splits
X of n labels with deficits d(X) = r(X) − |G ∩ X|. Suppose min d ≤ k.
For every proposal assume

* on Y = E − X the matroid M/X has t_c ≤ u, where t_c is the maximum
  nullity of a restriction without circuits of size at most c,
* all cocircuits of M|X have size at most a.

Only the second side of the sampling process needs the absolute
size bound. We can swap roles by reversing prices and taking the dual.

Let F be the maximum number of flats of corank at most k in any
M|X, including X itself. Put s = p^c, w = p^(a−1), with 0 < p ≤ 1.
We can select an original proposal I with

    E d(I) ≤ u + 2k/s + 6 ln(2mF)/(sw)                            (1)

in expected O(n + a p n log(2n)) comparisons. Moreover

    F ≤ Σ_{i=0}^{min(n,ak)} binom(n,i).

For fixed a,c and p = 1/ceil(log₂(2n)), the comparison cost is
linear. Compared with [peeling alone](PEEL_SAMPLE.md), we save a
factor of log n in the coefficient of ln m even with nonzero error.
The charge for k includes describing the flat. For k ≥ 1 this adds
O_a(k ln(en/k)) inside the logarithmic menu budget when k ≤ n.
At a = c = 1 and u = 0 the [specialised basis
algorithm](FRACTIONAL_PROBES.md) avoids this extra logarithm.

Peel the selected *original* local problems at linear cost for
fixed a,c. The resulting prediction makes at most u + 2d(I)
membership mistakes. Thus (1) of order n/D suffices for exact
expected linear comparisons by [one repair](../repair/REPAIR_FRONTIER.md),
where b = 1+log₂(1+log₂ n) and D = b(1+log₂ b).

## Two facts about deletion

Work on X together with any surviving outside set P ⊆ Y. Write j
for the deficit of X on this instance. Replace X by T ⊆ X and
**delete** X − T from the instance. Denote the new deficit by j'.

1. Always j' ≥ j − (r(X)−r(T)). Every outside winner remains a
   winner and total rank cannot increase. Thus the number of inside
   winners cannot increase.
2. Let W be the winners in X before trimming. For T the closure of
   W in M|X we have j' = 0 and r(X)−r(T) = j. Indeed W survives
   and spans T. More generally any T containing W of rank |W| works.

A corank-i flat T omits at most ai labels. Extend a basis of T by
i labels to a basis of X. Each omitted label belongs to a fundamental
cocircuit of one of the added basis members, since otherwise it would
be spanned by the basis of T. The union of these i cocircuits is
exactly X − T. This proves the counting bound. All cocircuits on
T still have size at most a, by contraction in the dual.

## Why the order matters

Draw a common pilot at rate p and sort it. For each proposal keep
only its sampled Y as P, keeping **all** X for now. By
[the first thinning step](PEEL_SAMPLE.md#why-this-measures-the-right-thing)

    d(X) ≥ j pointwise,     j ≥st Binomial((d(X)−u)₊,s).

The algorithm need not know j. Now branch structurally over all the
allowed flats T of X. The two facts above give j' ≥ j−k on every
branch, and for an original proposal with d ≤ k at least one branch
is tight for **every** pilot outcome.

Applying the first thinning theorem directly to the trimmed proposal
would require a bound on M/T restricted to Y. We have only assumed
one on M/X. For example take X to be a basis of a rank-r uniform
matroid with r further labels. M/X consists of loops, but dropping
one basis member leaves a parallel class on Y. Even t₁ changes.

On the residual instance T ∪ P run only the last-label stage.
Take a−1 fresh common p-samples and use their union on T. Sort all
samples together. Discard variants with positive sample deficit,
giving them V = infinity. Otherwise V counts unsampled labels in T
whose addition would give positive deficit. The reversed-dual
argument from [the rematching test](LAST_LABEL.md#applying-the-experiment-to-a-split)
applies because t_a((M|T)*) = 0. Conditional on the pilot,

    E[2^(−V) | pilot] ≤ (1−w/2)^j' ≤ exp(wk) (1−w/2)^j.

Averaging yields E 2^(−V) ≤ exp(wk − sw(d(X)−u)/2).
The same scan of quantile thresholds as in the last-label test
now gives (1) with at most mF variants. Every threshold is still
a label in the common sorted sample or a sentinel. The selected
variant only tells us which original proposal to use.

## Choosing the flat menu after seeing the pilot

More generally give the original proposals prior weights summing
to one. **After** the pilot, split each weight among any list of
trims, possibly depending on the whole pilot and its sorted order.
Require rank drop ≤ k and t_a((M|T)*) ≤ v. Let H > 0 be a known
upper bound on the expected negative natural log of the total mass
of exactly tight trimmed instances. Then (1) becomes

    E d(I) ≤ u + 2(k+v)/s + 6H/(sw).                             (2)

This version needs no absolute cocircuit bound. The pilot may also
help identify cheap descriptions of trims. The required mass is
measured before the fresh last-label samples.

Indeed the conditional bound gains a factor at most exp(wv).
Take the weighted sum of exp(sw(d−u)/2 − w(k+v)) 2^(−V).
Its expectation is at most one since each original proposal keeps
its total mass throughout the pilot. For H<n run n quantile rounds
with fraction H/n, measuring prefixes by weight. If the tight mass
is exp(−h), at most hn/H successful tests occur and the sum of the
discarded fractions is at most h. So expected probe cost is at most
2n and E V(I) ≤ H + E h ≤ 2H. Every saved distribution is bounded
pointwise by exp(h) times the pilot weights. Multiply the selected
exponential by exp(−h) before taking expectation. The result is
at most one, and Jensen gives (2). For H ≥ n the bound is trivial.
Uniform weights within each level and H = ln(2mF) give (1).

## Checks

[Lean](../../LinearMatroid/TrimSplit.lean) proves both deletion
inequalities from the greedy rank tests, with tightness stated for
any retained set containing the inside winners of the required rank.
The [checker](../../scripts/check_trim_split.py) enumerates all
splits, pilot subsets on Y and trims on small binary and Vámos
instances. It checks the canonical flat, the size and inheritance
bounds, and the effect of every wrong guess. The probability and
menu arguments are written proofs. Constructing sufficiently small
menus on general matroids remains open.
