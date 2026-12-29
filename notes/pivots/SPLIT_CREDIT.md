# Repeat balanced splits without multiplying the loss

[Shared exceptions](SHARED_EXCEPTIONS.md) bounds all ordinary flips together and restores local prediction hardness throughout a public refinement.

[Signed changes](SIGNED_SPLITS.md) allow cancellations in both the comparison bill and the final prediction, even with superlinear total changes.

The [single prefix estimate](TRACE_SLACK.md) can be used recursively.
A child need not attain the same worst-case price as its parent.
We spend part of the difference on comparisons and guesses to
recover the two properties needed by the prefix proof.

## What the algorithm does

Use the [local record](../prediction/LOCAL_RECORD.md) at price 1/R,
with d = 0.1735 and η = 0.001. Its prior is known. Fix a depth h.
On the record there is a deterministic procedure with these guarantees.

* At the root choose a balanced bipartition **before any comparisons**.
  Form the restriction to the first half and the contraction of that
  half onto the second. No claim is made that the halves are in
  weight order.
* Run the two children separately. Each can make comparisons inside
  its own part, guess and force some bits, then choose a balanced
  bipartition of its remaining labels, again without testing the
  proposed boundary. No information from a sibling is needed, even
  to design the conditional law used at a later node.
* After h splits along each continuing path and a final cleanup,
  each pending problem has size at most ⌈n/2^h⌉. The expected number
  of comparisons used so far is O(n h log²(2R)). The expected
  number of labels fixed is O(n h log²(2R)/R).
* Joining the guesses and the **exact** pending answers gives an
  arbitrary mask with O(n h log²(2R)/R) expected mistakes. Any
  errors in predictions used instead of exact pending answers add
  one for one. Only the preparation comparisons are included above.

For instance h = ⌊R/log³(2R)⌋ gives o(n) mistakes and o(nR)
preparation comparisons, with an exponential reduction in maximum
piece size as a function of h. The [one-shot fixed partition](TRACE_SLACK.md#a-fixed-partition-requiring-no-preparation-comparisons)
used no preparation at all but only reduced size by a factor of order h
at the same error scale. Here the later splits are adaptive. This is
a different tradeoff from [learning actual gaps](DIRECT_GAPS.md), which
can handle far more pivots but uses comparisons across the eventual
parts.

## One budget for each inherited law

For any current minor and law on m labels write W for the sum of
membership variances, V for the best expected Hamming error plus
comparisons divided by R, and

    D = d m + η W − V.

D is nonnegative by the record ceiling. Keep the actual induced
prior at each node, without minimising D over other priors.
We use the following two rules.

**Split.** Choose any ordered partition fixed under the current law.
Let L be the expected Hamming distance between the current answer
and the union of the exact slice answers. Hand each slice its own
marginal order law. Then

    Σ D_child ≤ D + (1+η)L.                                     (1)

Indeed run a best predictor in each slice. The parent cost is at
most their summed values plus L. The sum of their W's exceeds W
by at most L, since x(1−x) is 1-Lipschitz and the actual order
couples the two masks. No independence is needed.

**Cleanup.** In one current part choose a finite policy of comparisons
and batch guesses. Contract guessed winners and delete guessed losers.
Write q for the expected number guessed, e for expected errors against
the optimum just before each batch, c for expected comparisons divided
by R, and J = W − E W_after. Maximise

    0.08 q + η J − 2c − 4e.                                    (2)

Stopping immediately is allowed. With repeated comparisons removed
and each batch nonempty there are finitely many relevant policies.
Using only the current local law, optimise before observing any
outcomes. Every reached leaf of positive mass admits no continuation
of strictly positive payoff by telescoping J. All these searches
are free in the comparison model.

By [forcing](../prediction/BATCH_SPILL.md), each mistake can change
at most one additional bit on remaining labels. An optimal residual
predictor therefore gives V ≤ c + 2e + E V_after. Substitution gives

    E D_after + d q + η J ≤ D + c + 2e.
    E D_after + 0.09 q + c + 2e ≤ D.                           (3)

The second line uses nonnegative payoff. There is no need to bound
the sign of J. This local form of [posterior cleanup](../prediction/CLEAN_POSTERIOR.md)
lets the child spend its own deficit, even when the two child laws
are correlated.

## Why every clean node can split

At a terminal law of cleanup, every comparison experiment with C
expected comparisons has expected total squared marginal movement
at most 2000 C/R. This is (2) with no guesses and total variance.
A batch of u guesses after comparisons has J ≥ −e, since conditioning
only decreases variance in expectation and the remaining spill is
at most e. Hence no experiment costing at most Ru/200 can report
u > 0 bits with at most u/64 expected mistakes. Indeed
2/200 + 4.001/64 < 0.08. These same properties hold at the root
directly by the local record. In particular a nonempty clean node
cannot be a singleton, and sorting gives R = O(log(2m)) there.

These are exactly the inputs needed for the prescribed-rank proof
of [trace slack](TRACE_SLACK.md). For clarity, take b a sufficiently
large fixed power of R. The small disjoint problems of size at most
b in the shattering argument can be sorted in O(u log(2R)) comparisons,
below Ru/200 for sufficiently large R. Thus the same shattering bound
holds on every clean node. The doubling-batch argument uses only the
movement bound and R = O(log(2m)). Consequently the expected slack of
a real prefix of size ⌊m/2⌋ is O(m log²(2R)/R). For bounded R enlarge
the constant. Choose a set A of that size minimising slack using the
current marginals alone. Stably promoting A adds exactly
r(A)−|G ∩ A| winners in A and loses the same number elsewhere.
Thus the balanced split has

    L ≤ C₀ m log²(2R)/R                                       (4)

for one absolute constant C₀. Neither the sample used to prove this
estimate nor the true prefix is requested by the procedure.

One may even restrict cleanup to concatenations of two kinds of
experiments and stopping at their boundaries. Allow sorting disjoint
small blocks followed by forcing guesses on those blocks, and allow
sampling a pivot by sorting a sample followed by comparing a prescribed
number of random labels to it. Include a fixed pivot and allow the
whole part as a block when m ≤ b. These suffice for the two tests
above. For the movement bounds fix the independent sample IDs and
exposure order first and average the resulting inequalities. For
small m the impossibility of sorting and forcing the whole answer
at cost ≤ Rm/200 gives the needed size bound. This restriction is
optional.

## Sum over the recursion

Let S sum the expected split discrepancies over the tree. Let q,c,e
now denote sums over all cleanups. Sum (1) and (3), averaging at
the law of each node. The deficits cancel, leaving

    E Σ_pending D + 0.09 q + c + 2e ≤ D_root + 1.001 S.          (5)

Each node may forget labels outside its own part. Conditional on
its ancestor path, its local transcript has precisely the distribution
used for its policy, because that path and the policy do not depend
on sibling results. One can sum expectations without conditioning
on sibling transcripts. In particular the D's on the left use
local histories. Conditioning on the entire computation would be
a different assertion.

The root has D_root = 0. Each level has total size at most n, so
(4) gives S ≤ C₀ n h log²(2R)/R. The final lifted error is at most
S + 2e in expectation by the triangle inequality. This proves the
bounds and also works for any starting law through the ceiling
with an initial cleanup and the D_root term retained in (5).

The first split is free and every later cut is chosen from its
current prior, but acquiring those priors can cost comparisons.
The argument does not give a fixed hierarchy for the original law.
Also h may have to reach log₂ n to solve all the leaves. Neither
the error nor the preparation bound is adequate at that depth.

## A sufficient target on arbitrary priors

Now choose **one fixed** sufficiently large R, independent of size.
Start from any prior, run cleanup even at the root, and continue
until no live labels remain. Use only the two kinds of experiments
above if desired. There is a direct bound that needs no record
ceiling. Each cleanup has nonnegative payoff, and the total number
of forced labels is n. Each split can raise the summed variance
by at most its expected disagreement by the same coupling as in
(1). The initial variance is at most n/4. Summing (2) gives

    2c + 4e ≤ 0.08025 n + 0.001 S.
    E final mistakes ≤ S + 2e ≤ 0.040125 n + 1.0005 S.

Consequently it would suffice on **every** known prior to choose
splits with S ≤ 0.13 n in expectation over the whole tree.
Equivalently, for the two-part stable splits it suffices to keep
the sum of the conditional slacks of the chosen sets below 0.065 n.
One may allow unequal nonempty parts for this target. The resulting
prediction has at most 0.17019 n expected errors and uses at most
0.04019 R n expected comparisons. Both numbers are prior averages.
For a single worst-order predictor apply finite minimax to mistakes
plus comparisons divided by 20R. Its expected loss on each order
is at most 0.1722 n before rounding. A small fixed rounding allowance
still fits [ticket repair](../repair/REPLAY_LIMIT.md), giving exact
expected linear optimisation. This argument works uniformly on all
matroids if the target holds uniformly.

In particular, if linearity fails, for each fixed large R some
prior forces more than 0.13 n expected cumulative disagreement
for **every** such choice of cuts. This includes the balanced rule
above. For that rule (4) forces expected total volume at split nodes
at least Ω(nR/log²(2R)). The obstruction must persist across many
levels despite the freedom to clean between splits. We have not
proved the required cumulative bound.

[Lean](../../LinearMatroid/SplitCredit.lean) checks the cleanup
inequality, exclusion of cheap block predictions, the level step
telescoping over arbitrarily many levels and the final minimax budget. The conditional policy
construction and its use of the probabilistic trace bound are written
arguments.
