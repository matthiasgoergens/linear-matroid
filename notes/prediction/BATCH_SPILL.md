# How much of a wrong prediction reaches the next minor?

[A price per comparison](LOCAL_RECORD.md) gives a different hard prior
with an exact charge even for a single removed label.

[Safe reorderings](BATCH_WINDOWS.md) count which wrong guesses can cancel
together, with two small graphic examples showing the limits.

The [ticket theorem](../repair/TICKET_REPLAY.md) makes 17.4% error
sufficient for exact optimisation in expected linear comparisons.
Here are two consequences for attempts to reach that target.

* A partial prediction can use the full 17.4% allowance when its
  mistakes cancel inside the batch. We give an exact rank and
  greedy formula for the remaining charge.
* If linear optimisation fails, there is a single hard sequence
  with a quantitative restriction on **every** subset U. Its share
  of prediction error can differ from the average by at most the
  expected unused rank of U, up to sublinear error. This follows
  from a more general bound on how much a smaller auxiliary matroid
  can tell us via a matching.

All costs count weight comparisons. The sufficient conditions below
are open for arbitrary matroids.

## Force one batch

Fix a strict cheap-first order with optimum G. Guess the labels C
in and D out, with C and D disjoint. Write A for the rest.
Let K be the greedy basis after contracting C, and H the greedy
basis on A after also deleting D. Neither solve has to be performed
to run the prediction step. Define

    e = |C − G| + |D ∩ G|,       s = |(G ∩ A) △ H|,
    q = |(G ∩ D) − K|,           u = |(G ∩ H) − K|.

If we recursively predict H, the extra errors on lifting are at
most e+s by the triangle inequality. The old bound was 2e. Exactly,

    e+s = 2e − (|C|−r(C)) − (r(E)−r(E−D)) − 2(q+u).          (1)

Contracting C only removes winners among the other labels, by the
cheaper prefix test. Deleting D can only add winners on A. Thus
K ⊆ G and K−D ⊆ H. The winners of G in D or H consist of K plus
exactly q+u others. Substitute |K| = r(E)−r(C) and
|H| = r(E−D)−r(C) into the two symmetric differences to get (1).

Here q counts deletions whose true winners already disappeared at
contraction. The term u counts untouched winners lost at contraction
and restored by deletion. In the uniform rank-two matroid on four
labels in increasing order, contract label 4 and delete label 1.
The optimum goes from {1,2} to {1} to {2}. Both guesses are wrong
but the untouched labels are exactly right, with u = 1. Deleting
label 2 instead gives q = 1. In a direct sum of independent pairs
of parallel labels, guessing one winner and one loser per entire
pair always gives s = 0.

**Sufficient step.** On every nonempty current problem, find such
a batch with expected size at least γn and E[e+s] at most
0.174 E[|C|+|D|] for some fixed γ > 0, in expected O(n) comparisons
on each order. Predict the remaining minor recursively. Its expected
size shrinks geometrically. The expected total errors are at most
0.174 n since the removed sizes telescope. Apply the ticket theorem.
This argument even allows reporting different guesses on C ∪ D
from the ones used to force the minor, charging the actual reported
errors plus s. Formula (1) concerns the forcing guesses.

## A bound on the value of an auxiliary answer

Let δ be the infimum worst-case expected Hamming error fraction of
arbitrary mask predictors with any fixed linear comparison budget.
One can use a worst-case depth cap here by truncating at a large
multiple of the expected cost, losing arbitrarily little in error.
If exact expected linear optimisation fails then 0.174 ≤ δ ≤ 1/2.

There are matroids with priors on orders, n tending to infinity,
such that after any experiment
of expected O(n) comparisons the following holds. Include all coins in the
transcript T. Put

    pᵢ = Pr[i ∈ G | T],      bᵢ = min(pᵢ,1−pᵢ),     R = Σ bᵢ.

Then E R = δn + o(n). From T choose any auxiliary matroid of size
m ≤ n using original keys, possibly in reversed order with public
tie breaks. Match some of its labels injectively to original labels.
Each matched label can predict the corresponding original bit by
copying or complementing its auxiliary optimum bit. Use posterior
majorities elsewhere. Let L be the conditional expected Hamming
loss if the **true** auxiliary answer is used. Then

    E[R − L] ≤ δ E m + o(n).                                  (2)

The experiment may use the prior. The auxiliary answer is purely hypothetical.
In particular one can maximise the left side less the price δm at
each transcript, including the empty choice. For a fixed auxiliary
problem this is maximum weight matching with edge benefit bᵢ minus
the smaller of the agreement and disagreement probabilities between
the two bits. Negative benefits may be ignored.

**Proof.** At stage j choose an integer cⱼ ≥ j for which a depth
cⱼ n predictor achieves error at most (δ+1/j)n everywhere. At
depth 4cⱼ n there is some instance with a prior forcing expected
loss at least (δ−1/j)n for every predictor. Otherwise finite minimax
on each matroid would beat the infimum for large j when δ > 0.
More explicitly use the supremum over matroids of the finite game
values, which is at least δ. Rational mixtures can approximate the
finite optima by free search. The sizes go to infinity since bounded
instances can be sorted. We only need this argument when δ ≥ 0.174.

We can arrange that the starting prior already has near-minimal
majority loss. At the current prior let V be the least expected
Hamming loss achievable at depth 2cⱼ n, and R₀ the loss with no
comparisons. First run the
cⱼ n predictor, so expected majority loss is at most (δ+1/j)n.
At each resulting leaf compute V as above. Its mean is at least
(δ−1/j)n by the original depth bound, and V ≤ (δ+1/j)n on every
leaf by using the predictor again. Thus the two nonnegative gaps
R₀−V and (δ+1/j)n−V sum to at most 4n/j in expectation. Choose a
leaf at which their sum is at most that. **Take its conditional law
as the new prior.** No preliminary transcript is needed on this
prior. Its zero-cost majority loss is at most (δ+5/j)n and every
depth 2cⱼ n tree still incurs at least (δ−3/j)n.

Cap the experiment at cⱼ n and use no auxiliary problem on overflow.
Posterior majority can ignore the experiment and is subject to
the depth lower bound, giving the claim on E R.
Now run the same predictor afresh on the chosen auxiliary matroid.
Each wrong auxiliary bit can hurt at most one output. Hence

    (δ−3/j)n ≤ E L + (δ+1/j) E m.

This proves (2). All these statements survive removing the cap
because Markov bounds overflow probability by O(1/cⱼ) and
all losses are bounded by n. The same argument allows any decoder changing at most one
output per changed input bit on the entire Boolean cube.

## A rank inequality on the same posterior

Write b(U) and p(U) for sums over U. Then

    E max_U [ abs(b(U)−δ·|U|) − (r(U)−p(U)) ] = o(n).             (3)

To see the upper side, solve just the restriction to U. Every global
winner there persists, so copying its answer costs exactly r(U)−p(U)
expected errors there. The benefit is b(U) minus that slack. Apply
(2) with m = |U|. For the lower side contract U and solve the complement.
Its winners are global and their number is r(E)−r(U), so copying
costs **the same slack** on the complement. Use E R = δn + o(n).
For each side choose its own maximising U after T. Both maxima are
nonnegative by taking the empty set, so their sum bounds the joint
maximum. This proves (3).

For example, both vectors p ± (b−δ) obey all upper rank inequalities
up to o(n) expected maximum excess. Taking U to be all labels with
pᵢ above 1−δ/2 and using r(U) ≤ |U| bounds the total excess above
that cutoff by o(n). Taking the complement of all labels below δ/2
and using r(U) ≤ r(E) gives the corresponding lower tail bound.
At a tight rank cut, both shores must carry their share of the
uncertainty. Unlike an asymptotic tight-cut test, (3) also prices
a linear amount of unused rank.

One further test uses (1). For any transcript-dependent C,D, simply
use the remaining minor with identity matching and the forcing guesses
on the removed bits. Majority can only do better on those bits.
Consequently

    δ E[|C|+|D|] + E[|C|−r(C)+r(E)−r(E−D)+2(q+u)] ≤ 2 E e + o(n).

Finding batches that violate this on every candidate hard sequence
would suffice. We have no proof that such batches always exist.

## Checks

[Lean](../../LinearMatroid/BatchSpill.lean) proves (1) directly from
the rank interface, lifting with separate reporting and forcing masks,
the matched-bit error inequality and the scalar record and rank bounds.
The prior construction, expectation arguments and recursive algorithm
remain written proofs. [Enumeration](../../scripts/check_batch_spill.py)
checked 29,484 mixed batches on four-column binary presentations,
Fano and Vámos. There were 6,897 with positive q and 1,602 with
positive u.
