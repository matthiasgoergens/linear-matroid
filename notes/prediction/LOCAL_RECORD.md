# A hard prior at the scale of a single label

[Five references](../prediction/PAID_BOX.md) use paid samples in arbitrary contractions and allow exact agreement on every common tight set after comparisons.

[Twelve bases](TWELVE_BASES.md) simultaneously approximate the ranks of all actual prefixes on these priors.

[Public buckets](../pivots/PUBLIC_BUCKETS.md) gives a modified hard prior with one fixed balanced partition into a tower of buckets, correct after O(n/R) expected deletions.

[Adaptive probe credit](PROBE_CREDIT.md) bounds log loss at the expected number of membership probes using an approximate reference mask.

[Prediction across grids](../pivots/GRID_DEFICIT.md) constrains the prediction values on all long intervals around a typical label at once.

[Cleaning up the posterior](CLEAN_POSTERIOR.md) restores a local guarantee without additive losses after comparisons and omissions.

[Codes for many pivots](../pivots/SLACK_CODE.md) bound how many low-slack splits can coexist in any interval on this prior.

The [batch argument](BATCH_SPILL.md) allowed an additive o(n) loss.
That can swallow the whole gain from one pair or one small set.
There is a different choice of prior with **no additive loss**. Its
price per comparison also measures the finite-size complexity of
exact optimisation up to absolute factors.

Let R(N) be the maximum, on matroids of sizes 1 through N, of the
optimal worst-order expected number of comparisons for exact minimum
basis divided by size. All answers use a strict order, with free
structural computation. Put

    d = 0.1735,       η = 0.001.

For every N ≥ 2 there is a price a > 0 with **1/a = Θ(R(N))** and
a matroid of size n ≤ N with a prior on orders having all the following
properties. Write G for the true answer, pᵢ for membership probabilities,
and f(S) = r(S) − p(S) for expected unused rank.

* Every single label has **0.0867 ≤ pᵢ ≤ 0.9133**.
* Any experiment costing c expected comparisons and producing
  transcript T has expected total squared movement of membership
  probabilities at most ac/η. The same experiment can certify at
  most ac/d labels in expectation. The prior may be used in the
  experiment. A certificate need only be valid on its support.
* Give any mixed batch of guesses after T. Let k count guesses, e
  count errors and s count decisions changed on the remaining labels
  by forcing the guesses. Then

      d E k ≤ ac + E[e + (1+η)s] ≤ ac + (2+η) E e.             (1)

  In particular [simultaneous cancellations](BATCH_WINDOWS.md)
  now count even on batches of sublinear size.
* For **every pair** of subsets S,T of the ground set, m = |S △ T| > 0,

      (d − a R(m)) m ≤ (2+η) (f(S)+f(T)).                     (2)

  Thus sets nearly filled to rank cannot differ by an inexpensive
  small problem. More precisely one can replace m R(m) by the
  expected cost of solving the slice on S △ T after contracting
  S ∩ T. Its input law is the induced order under the prior.
* Every m-label X has nullity and dual nullity each at most
  a m R(m)/d. Every circuit and cocircuit has at least 1+d/a labels.

If the linear conjecture fails, take N with R(N) tending to infinity.
Then a tends to zero, and n tends to infinity too. In particular every
set on a scale with R(m) = o(R(N)) has connectivity at least
(1−o(1))m, **uniformly** over the set. For example it suffices that
(1+log* m) log₂(2+log* m) = o(R(N)) by the
[general bound](../general/FUTURE_TREES.md).
We do not know how fast R(N) grows or whether it grows at all.

## Put a price directly on errors and comparisons

For a prior π let V(π) be the least expected value of

    wrong membership bits + a · comparisons

over comparison trees predicting an arbitrary mask. Write
W(π) = Σᵢ pᵢ(1−pᵢ). For a given price maximise

    (V(π) − η W(π)) / number of labels

over all nonempty instances up to N and all priors. Trees can omit
repeated queries. There are finitely many relevant trees, hence the
maximum is attained and continuous in a. At zero price it is zero.
At price one, a rank-one pair with a fair order gives at least
1/2−η/4. Choose a price in (0,1) for which the maximum is d. Among
maximisers choose one of smallest size. This is the claimed prior.

For clarity, the price has an operational interpretation in both
directions.

1. An exact solver gives V ≤ a n R(N). Thus d ≤ a R(N).
2. On **every** m-label instance through N and every prior,
   V ≤ (d+η/4)m = 0.17375 m. Finite minimax, with arbitrarily small
   rational rounding, gives a single randomised predictor per
   matroid paying at most 0.174 m on each order. It makes at most
   0.174 m expected errors and costs at most 0.174 m/a expected
   comparisons. Apply [ticket repair](../repair/TICKET_REPLAY.md)
   to get R(N) = O(1/a).

For the last step it matters that the constant in repair is linear
in the predictor cost. Every pilot or residual is no larger than
its parent. At fixed accuracy [decision replay](../sampling/TILT_PAIR.md#2-replay-for-decisions-including-absolute-error)
uses a constant multiple of the input comparison budget. Capping
training multiplies that cost by another absolute constant. The
batched updates cost expected linear comparisons independently of
the predictor. The scan and generation sums use only the fixed rates
and numerical margin in ticket repair. Thus the finite ceiling suffices
and the constant is uniform in a. This direction uses the written
ticket theorem. The local inequalities at a given price use only
the finite optimisation defining V.

## Charge a compression

Run any experiment on the maximiser. At a leaf keep some coordinates,
and supply one or more auxiliary matroids predicting disjoint sets
of those coordinates, one auxiliary bit per kept bit. Use original
keys with comparisons simulable at unit cost. Permutations and
complements of output bits are allowed. Report guesses for the
other k coordinates. Let s be the total Hamming error on the kept
coordinates **if the auxiliary answers were exact** and e the number
of wrong reported guesses. Write

    B = E Σᵢ (Pr[i ∈ G | transcript] − pᵢ)²,
    U = E sum of posterior bit variances on removed coordinates.

On each auxiliary problem use its own best predictor for the
conditional input law at that leaf. Ignore information from siblings.
Let g be the expected sum of child shortfalls d·size + ηW − V,
nonnegative by maximality. The full inequality is

    d E k + g + η(B+U) ≤ ac + E[e + (1+η)s].                  (3)

Indeed the sum of expected child variances is at most W−B−U+E s.
Total variance gives the first three terms. Replacing a true kept
bit by its auxiliary value changes its variance by at most its
conditional disagreement probability, since t(1−t) is 1-Lipschitz.
Complementation preserves variance. The predictors together pay at
most the sum of their values plus e+s by the triangle inequality,
in addition to the preparation cost ac. Subtract the parent value
dn+ηW to get (3).

Taking the original problem as sole child gives the movement bound.
For a forced batch the child is the remaining minor. Each mistake
changes at most one further label by [the exact identity](BATCH_SPILL.md#force-one-batch),
so s ≤ e. This proves (1), including the certificate special case.
Taking one majority guess without comparisons gives
min(pᵢ,1−pᵢ) ≥ d/(2+η) > 0.0867. No averaging over labels is needed.

There is no nonempty proper set with f(S) = 0 on the smallest
maximiser. Otherwise solve the restriction to S and the contraction
by S as two auxiliary problems. Both lift exactly since G fills S
almost surely. Equation (3) forces both smaller instances to attain
the same record, a contradiction. In particular the matroid is
connected.

## Apply the charge to a rank interval

Take disjoint P,X and put Q = P ∪ X. Solve the slice on X after
contracting P. Write H for its optimum. Pointwise,

    |(G ∩ X) − H| ≤ r(P) − |G ∩ P|,
    |H − G|       ≤ r(Q) − |G ∩ Q|.                            (4)

Indeed the optimum on Q contains G ∩ Q by restriction, and contains
H since contracting P only adds predecessors on X. This proves
the second bound. Subtract the difference of the two sizes, using
|H| = r(Q)−r(P), for the first. Predict H on X and force these
guesses. Inequality (1) bounds d|X| by the priced comparison cost
plus (2+η)(f(P)+f(Q)). Set P = S ∩ T and Q = S ∪ T. Submodularity
of f gives (2). For random choices after comparisons, include the
preparation cost and take expectations of the **realised** slacks
in (4), or use posterior marginals at the time of choice.

Another option is to report **only the rejected labels of X**.
At most the lower slack in (4) can be wrong. Thus for a slice solve
of expected cost c,

    d (|X| − r(P ∪ X) + r(P)) ≤ ac + (2+η) f(P).              (5)

At P empty this bounds nullity. Reporting only winners and putting
Q equal to the whole ground bounds dual nullity. Add the two bounds
and subtract from |X| for connectivity. A circuit of size t needs
only t−1 comparisons to certify its maximum as a loser. Dually
a cocircuit minimum wins. Equation (1) gives the girth claims.

## What remains

A way to disprove the hard sequence would suffice even at very
small scale. For instance find a positive expected number of guesses
at expected comparison cost O(E k) with E[e+(1+η)s] ≤ (d−ε) E k,
uniformly for some ε > 0 on the proposed records. There is no need
for a positive fraction of the entire input, or even a uniform lower
bound on E k. The cost must include finding the batch. Our bounds
constrain where one could look but do not construct such a batch.

[Lean](../../LinearMatroid/LocalRecord.lean) proves (4) from the rank
axioms, the uncrossing bound, finite rational posterior variance drift,
variance stability and the arithmetic of (3), (2), (5) and the
single-label cutoff. Compactness, minimax, the choice of the price,
and construction of conditional comparison trees are written proofs.
