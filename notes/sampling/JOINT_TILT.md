# Edit both sides of a Karger sample in one pass

[Editing unequal rates](BAND_EDIT.md) gives a transfer inequality across product laws and crosses the single-rate barrier.

[Matching rates to survival](MATCHED_RATES.md) improves the sufficient retention fraction below to 72.7% using one product sample.

**Sufficient condition for expected linear comparisons on all
matroids.** On every matroid presented as two disjoint bases of
size r, in expected O(r) comparisons on every strict order, find
a set Y of r labels. Let X be its complement. Name I ⊆ Y such that

* every member of I wins on restricting the problem to X ∪ I,
* E|I| ≥ **0.735 r**.

This improves the earlier [retention threshold](../adaptive-tests/THIN_RESTRICTION.md)
of strictly more than 0.75 r. The first condition is pointwise.
The algorithm need never learn which of I win globally.

For instance, it suffices to find a cheap equal-rank relaxation
with expected [total local rank loss](../adaptive-tests/DEFECT_ROUTES.md)
at most 0.265 r. No such construction is known here in general.

The improvement uses the hypothesis twice. It first reduces rank.
Then we use its predictions inside the sampling algorithm on the
smaller problem. We can thin likely losers and promote likely
winners **on the same sample**, without paying for an exact answer
before deciding which labels to edit.

## A sampling inequality

Take any n-label matroid of rank k with fixed hidden cheap-first
order. Use public tie breaks. Suppose on every restriction we have
a membership predictor with expected fraction correct at least c,
costing expected linear comparisons. Predictions may be arbitrary
masks. Fix rates 0 < a < p < b ≤ 1 with p = 2ab.

Buy one exact restriction solve on a set F and certify losers by
[filtering](SAMPLE_CUT.md) against the result. Count each label of
F as one unit of recursive cost. For any fixed ε > 0 we can attain

    E[#certified losers − |F|]
      ≥ (1−b)n − k/b + (b−a)(cn − k/p) − εn.                (1)

This holds on every order with expected O(n) additional comparisons.
Constants can depend on the rates and ε. The use of a finite game
makes this a comparison result only.

### Pilot and edits

First fix any prior on the order. Let S be an independent rate-p
sample. Write K(S) for all labels not spanned by their strictly
cheaper sampled predecessors, including tests of unsampled labels.
Then S ∩ K(S) is the greedy answer on S.

Use [decision replay](TILT_PAIR.md#2-replay-for-decisions-including-absolute-error)
to train on independent masks before seeing S. Let H be the training
transcript. After H and S, mark i high when

    Pr[i ∈ K(S) | H,S] > 1/2,

and low otherwise. The table is free to compute. The status of i
ignores its own coin and can only move from high to low as S grows,
because the conditional law of the order given H is independent
of S. Write m for expected low count, z for E|K(S)| and l for
expected low count in K(S). Then for arbitrarily small η > 0,

    m + z − 2l ≥ (c−η)n,             pz ≤ k.                  (2)

Indeed the left side is total expected correct decisions on all
pilot tests. Inside S it is multiplied by p, and replay there loses
at most ηpn relative to predicting on the restriction directly.

Freeze the flags. Keep each sampled low independently with probability
a/p and every sampled high, giving D. Add each absent high independently
with probability (b−p)/(1−p), giving F. Only F is solved. The expected
size is am + b(n−m).

### The low winners cannot multiply

Write d for expected low count in K(F) and f for E|K(F)|. We claim

    ad ≤ pl,                ad + b(f−d) ≤ k.                 (3)

First count only survivors that are **included**. On removing lows
from S, every high winner persists and rank cannot increase. Thus
the number of included low winners cannot increase. On adding highs
to D, no previously rejected low can start winning. This gives an
upper bound pl on the final expected included low winners, even
though the flags were chosen using S.

For the lower bound, fix i and condition on the order, H, and all
coins except i's pilot and edit coins. Its own flag is fixed. Turning
its pilot coin on can only lower the other flags and hence can only
remove other final labels. Consequently the final survival bits u,v
when i starts absent and present obey u ≤ v. The edit coin at i has
no effect on its survival. Its final inclusion probability is a or b
and its inclusion is positively correlated with survival. For a low
label the joint mean is av ≥ a((1−p)u+pv). For a high label the joint
mean exceeds b((1−p)u+pv) by p(1−b)(v−u). Sum separately by flag.
This proves (3), since all included survivors together count rank.

### Cancelling the unknown number of low labels

By (3),

    f ≤ k/b + (1−a/b)d ≤ k/b + 2(b−a)l.

Subtract this and E|F| from n. The result is at least

    (1−b)n − k/b + (b−a)(m−2l).

Now use (2). The choice p = 2ab makes the unknown low count cancel.
This is where the second edit buys something over the
[mixture of two policies](TILT_PAIR.md#feedback-helps-in-both-directions).

Cap the preliminary training cost at a sufficiently large constant
times n, using the empty sample on abort. Markov costs arbitrarily
little in units of n since the payoff is bounded. The pure strategies
are now finite decision trees with a choice of sample at the leaf.
Finite minimax gives one mixture for every order. The game uses
only the true count of filter rejections less sample size as payoff,
so soundness is independent of the prior. The mixture can be found
by free enumeration, with arbitrarily small loss for rounding.
Run the exact solve and the expected-linear filter after choosing
the sample. This proves (1).

## When the predictor supplies its own smaller problem

The following slightly more general hypothesis suffices. On two
bases supply X of size r and **any** matroid Q on X of expected
rank at most 0.265 r whose losers are all global losers. No answer
of Q need be computed. For the retention version use Q = (M/I)|X.
Every global winner in X survives restriction to X ∪ I. Contracting
the winning I preserves all other decisions there.

Predict Y = E−X. At most rank(Q) true winners are in X, and both
predicted and true bases in the bit count have size r (Y itself
can be dependent). Thus at least 73.5% of bits are correct in
expectation. [Shared padding](../structure/SHARED_PADDING.md) transfers
this to every matroid with arbitrarily small additive loss.

Take a = 17/40, b = 7/10, p = 119/200. Use c = 0.734 after padding
and ε = 1/5000. Apply (1) to Q, conditioning on the entire first
stage and using fresh coins. Its right side is affine in the rank.
Averaging over the first stage gives expected surplus at least

    [(3/10 + (11/40)·0.734) − (225/119)·0.265 − 1/5000] r
      ≥ r/2000.

This use of expectation permits occasional very bad predictions.
The exact sample call has at most r labels.

Finally apply the [two-basis reduction](../projections/PARTIAL_STEP.md)
on an arbitrary n-label input. It produces two bases of size r ≥ n/4
with winners that lift to decisions in the original problem and r ≤ n.
Run the construction on the reversed dual of that padded instance
so its losers give the required winners. Recurse on the paid sample
and the original input minus all certified decisions. Conditional on
each input their expected total size is at most (1−1/8000)n. Generate
the recursion first with mathematical answers. The expected total
size over all generations is at most 8000n, hence the recursion
terminates almost surely. Implementing the calls recursively is exact
and costs expected O(n) comparisons.

[Lean](../../LinearMatroid/JointTilt.lean) verifies the included-low
bound directly from rank axioms, the conditional thinning calculation
and the numerical inequalities for the displayed rates. The high
calculation is in [TiltPair](../../LinearMatroid/TiltPair.lean).
Replay, minimax, padding and the expected recursion use written proofs.
