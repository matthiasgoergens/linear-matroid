# Charging exact calls inside a partial prediction

[Positive pins](../pivots/PREFIX_PINS.md) recover almost all coarse price addresses by comparing only a vanishing fraction of the labels on these priors.

[A fresh half of the survivors](../sampling/FILTER_RESIDUAL.md) is almost a
basis when sampling stalls. A certificate algorithm just on balanced
instances with small random rank deficit would lower the paid threshold
below 3/4.

[Correlated filters](../sampling/FILTER_COUPLING.md) separate the paid sample
from the rank analysis by coupling a different extension to each
label. Sampling pairs together gives a linear net gain on a family
where the ordinary independent filter loses at every rate.

[Single insertions](../sampling/MASK_BOUNDARY.md) certify additional losers
whenever two independent filters disagree on many labels. At the
paid endpoint one solved sample predicts every fresh sample with
sublinear expected error.

[Two sampling policies](../sampling/TILT_PAIR.md) convert any fixed prediction
advantage on two-base matroids into a quadratic improvement in
certified progress. Repeated replay preserves bit decisions.

[Replaying experiments](../sampling/MASK_REPLAY.md) removes the restriction on
seeing the sample. At the sampling endpoint it yields fixed two-base
instances resisting every linear-cost membership predictor with
positive constant advantage.

Suppose linear comparison optimisation fails. For **every fixed integer
d ≥ 2** we can replace the upper endpoint 23/24 in the
[critical density theorem](CRITICAL_DENSITY.md) by

    3/4 + 1/(4d).

The priors and critical rank fraction may depend on d. The marginal
tail cutoff changes to 1−1/(16d+1). The qualitative conclusions, including
uniform density, no cheap information and no denser approximately
correct auxiliary problem, persist. There is a new restriction on
experiments that call exact solvers.

At the upper endpoint something special happens. A random restriction
of the reversed dual gives a balanced problem in which even the
membership probabilities stay close to 1/2 on average after any
linear comparison experiment run **before** revealing the sample.
We can make the restrictions exactly unions of two disjoint bases
by changing o(n) winners in expectation. This also holds if the new
critical fractions approach 3/4 as d tends to infinity. It does not
transfer every property of the original hard priors.

## Price a recursive call before making it

Set a = d/(d−1), K = 16d+1. A predictor can call exact optimisation
on any matroid on a subset of the current labels, in either orientation.
It learns the canonical basis and pays the size of the subset. Calls
can be adaptive. Write Q for total size, W for the proposed winners,
f for their number of mistakes, and use the score

    |W| − a Q − K f.                                           (1)

Ordinary comparisons still have to cost expected O(n). Say a rank
floor t is easy if a predictor has expected score at least c n for
some c > 0 on every order of every nonempty instance satisfying
r(S) ≥ t|S| for all S. Only the predictor has this extra interface.
The final comparison algorithm implements every call recursively.

**If 1/2 is easy the general conjecture follows.** As in the
[critical proof](CRITICAL_DENSITY.md#what-counts-as-easy), orient an
m-label instance so a contraction of rank q ≥ m/4 has floor 1/2.
Run the predictor there. Trim W arbitrarily to at most q labels.
At most f guesses were removed, since the correct ones fit in q.
All correct labels lift. Thus with w retained guesses and e retained
mistakes in the oriented parent,

    E[w − a Q − 16d e] ≥ c m/4.

Thinning randomly could waste the money spent on calls. Trimming
instead uses the extra unit in K. Force the guesses by contraction,
truncate to the remaining rank, and repeat with fresh coins, reversing
and complementing as necessary. This is just a prediction path.
The [residual lemma](../sampling/NOISY_CORE.md#recursing-to-predict) gives a
rank-sized answer with misses at most the sum of the e's.

With exact calls provisionally supplied, expected total path size M
is at most 4n/c by charging to w, whose sum is at most n. This proves
almost sure termination by summing first to finite depth. Let Q now
denote expected total call size on this path and E the expected sum of
mistakes. Summing the conditional bounds gives

    a Q + 16d E + c M/4 ≤ n.                                  (2)

Run [one repair square](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
on the resulting prediction using rate 1/(2d) on both sides.
The expected total size R of its children is at most n/d + 8d E.
Since a ≤ 2 and 1/a + 1/d = 1,

    Q + R ≤ n − c M/(4a) ≤ (1−c/(4a)) n.

All predictor calls and all repair children are children of the same
exact solver. Define their inputs using mathematical answers before
executing them. The expected sum of sizes over generations is finite
by this strict contraction. With empty calls skipped the tree is finite
almost surely. Induction on that tree justifies all answers, and the
expected ordinary work per node is linear in its size. This charges
weight comparisons only.

## Where the new endpoint comes from

In the reversed dual of rank k take a Bernoulli sample of rate

    p = 1/(2a).

Buy its exact optimum, then [filter](../sampling/SAMPLE_CUT.md) all labels against
it in expected linear comparisons. Each rejection is a true primal
winner. The expected price is apn = n/2. Expected survivors are the
expected sample rank divided by p, at most k/p. Thus expected score
is at least n/2 − k/p, positive by a linear amount whenever the
floor t is fixed above 1−p/2. This is 3/4 + 1/(4d).

All remaining steps of the [critical construction](CRITICAL_DENSITY.md)
apply with (1). For clarity, elongation and truncation change only the
set of correct labels. They do not change the prices of the simulated
calls. Use the ordinary one-label rounding argument, without doubling.
In the finite minimax game exact calls are finite-valued tests with
finitely many choices, since matroids on subsets are finite in number.
Repeated tests may be cached. The experiment used to minimise the
remaining information gain uses ordinary comparisons only. At its
chosen leaf the resulting prior satisfies, for **every** procedure
using C expected ordinary comparisons,

    E[|W| − a Q − K f] ≤ n/j + 2n/j² + C/j³.                   (3)

Here j tends to infinity along the hard sequence. This follows by
splicing the paid predictor into the first game just as for ordinary
predictions. Calls inside a higher-floor predictor on an auxiliary
contraction are legal on the original labels. Lifting its answer
still costs at most K times the number of wrong auxiliary winners.
This proves the claimed one-sided obstruction. The tail bound follows
by guessing all labels with prior probability above 1−1/K.

## Equality forces an unpredictable filter

Work in the reversed dual. The next argument needs only (3) for
**correct** reports, with right side o(n) for every O(n)-comparison
procedure. Suppose k = pn/2 + o(n). This includes the case where
d varies, a stays bounded, and k/n−p/2 tends to zero.

Let S be a fresh rate-p sample, independent of the order. Write Lᵢ(S)
for the indicator that i survives, meaning it raises rank over its
cheaper sampled predecessors. This ignores i's own coin. Run an
arbitrary experiment spending expected O(n) ordinary comparisons
independently of the sampling coins. Let T include its transcript
and private coins. Then

    E Σᵢ |Pr[Lᵢ(S)=1 | T,S] − 1/2| = o(n).                     (4)

Even deciding which labels to guess can wait until the whole sample
is public. The comparisons in T cannot depend on S. The proof also
allows some sample-dependent comparisons, as specified below.

Write Z for the expected total survivors. Ordinary sampling and (3)
give n/2 − o(n) ≤ Z ≤ k/p = n/2 + o(n). In particular k−pZ = o(n).

### Lower the sampling rate where survival looks unlikely

Consider any set A of flags computed using S and expected O(n)
ordinary comparisons. For each fixed input order and fixed private
coins require that the flag at i ignores its own sampling coin and
is increasing in all other sampling coins. This permits comparisons
chosen in response to S provided the final flags obey this condition.

For fixed 0 < δ < 1/4, independently thin flagged members of S with
deletion probability δ/p. Call the result S'. Let Z' count expected
total survivors against S', and H,H' count expected survivors in A
against S,S' respectively. Write m = E|A|. We only buy the optimum
on S'. The expected price saving is aδm since each flag ignores its
own initial coin. Applying (3) to this algorithm gives

    aδm ≤ Z'−Z + o(n).                                        (5)

The key rank inequality is

    pZ' − δH' ≤ E rank(S') ≤ k.                               (6)

The usual independent sampling identity would be unjustified here.
Fix the order and all randomness except the two coins at i. Write
u,v for survival against S' when the initial i coin is off and on.
Neither value depends on i's thinning coin. Turning i on can only
remove other retained labels by monotonicity of their flags. Thus
u ≤ v. Write r for the probability of retaining i if initially
present, either 1 or 1−δ/p. Its conditional contribution to sampled
rank is prv, at least pr((1−p)u+pv). Summing proves (6).

Since S' ⊆ S, all old survivors persist, so H' ≤ H + Z'−Z. Combining
(5), (6) and k−pZ = o(n) gives

    (p−δ)aδm ≤ δH + o(n).

Divide by δ and then take δ arbitrarily small. We obtain H ≥ m/2−o(n)
for **every** such flagging procedure.

In particular set the flag when Pr[Lᵢ(S)=1 | T,S] < 1/2. Given T the
order law is independent of S. The posterior survival probability is
therefore decreasing in other coins and ignores its own. These flags
are legal, using free computation on the known prior. The difference
m/2−H is the total expected negative deviation from 1/2. The positive
deviation differs from it by Z−n/2 = o(n), proving (4).

If T depends arbitrarily on S, the posterior order law can change
when a coin flips. Then these particular flags need not be monotone.
The [replay proof](../sampling/MASK_REPLAY.md) handles this case separately.
For example with two parallel
labels in a known order, flag the earlier one for deletion only when
the later one is **absent**. Neither flag sees its own coin, but the
later label can survive only when its coin is off on outcomes where
the earlier label is present and thinned. This reverses the conditional
inequality used in (6).

### Converting the random restriction to two bases

Inside S survival is membership of the optimum of the dual restriction.
Let m = |S| and D(S) = max over U ⊆ S of |U|/2 − rank(U).
Conditional on S, the expected winner count in every U is bounded
by its rank. Hence (4) with the empty experiment gives E D(S) = o(n),
and E |rank(S)−m/2| = o(n) by summing the same deviations.

If m is odd discard one public label, changing at most two membership
bits. This cannot increase D. On the remaining m' labels elongate by
ceil(D(S)) and truncate at m'/2. Every subset has rank at least half
its size, so matroid partition gives two disjoint bases. Elongation
adds at most ceil(D(S)) winners, and truncation drops at most that
many plus the absolute rank imbalance after discarding. Thus only
o(n) membership bits change in expectation. By conditional expectation
and the triangle inequality, (4) persists on these balanced problems.

The order of quantifiers matters. One experiment on the full instance
precedes an independent random restriction. The [replay theorem](../sampling/MASK_REPLAY.md#one-fixed-balanced-instance-at-each-size)
now gives fixed instances resisting tailored experiments.

For the varying-d statement, choose a diagonal sequence of critical
instances with j tending to infinity and n large enough that rounding
errors vanish. Only zero-error reports enter (3) in the filter proof,
so K need not stay bounded. All rates p lie in [1/4,1/2).

## Verification

[Lean](../../LinearMatroid/PaidDensity.lean) checks the trimming and joint
recursion budget, sample and boundary arithmetic, error transfer,
monotone survival under feedback, the conditional covariance inequality
and the perturbation calculation. The algorithm composition, critical
prior argument, probabilistic conditioning and asymptotic conclusions
are mathematical proofs. We have no proof that the endpoint is attained
or that a hard sequence exists.
