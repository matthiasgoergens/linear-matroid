# A single extra projected loser can pay for a comparison

[Five bases](WIDE_CAP.md) suffice for the reversed test with arbitrary deletions and a linear margin on every successful run.

[A changing price](POWER_SURPLUS.md) lowers the cost of contracting above half rank and allows several simultaneous children.

The [majority criterion](../certificates/MAJORITY_CORE.md) looks for
a contraction with a linear excess of winners over other candidates.
Here is a different target. **Any positive net increase** in the excess
suffices. We need never solve the projection or guess any identities
in the original answer.

Fix an integer b ≥ 8. Set K = 64b². Work on nonempty matroids with

    2r(X) > |X|                     for every nonempty proper X,
    n/2 ≤ r(E) ≤ (3/4 + 1/b)n,
    r*(X) > (1/4 − 1/b)|X|          for every nonempty X.

We may also require girth and cogirth above any fixed constant.
The rank window can be made arbitrarily close to [1/2,3/4] by
choosing b large. All choices are made before asking for algorithms.

## The contraction test

Given any prior on strict orders, make c comparisons and specify
disjoint sets C,D. In M/C let z count winners among D. Neither z
nor any actual winner needs to be determined. Win at price t if

    E[ |C| + |D| − 2r(C) − Kz − tc ] > 0.                     (1)

Both sets may be empty. For example pay one unit for each
independent label contracted and earn one for each certified loser
of the contraction. A dependent C can be cheaper. One may take D
to be all labels outside C spanned by C and their respective known
cheaper predecessors. After any transcript the best D for a fixed
C includes exactly the positive terms

    1 − K Pr[x wins in M/C | transcript].

The choice of C can then be optimised for free. This is a way of
valuing competing comparisons without constructing a candidate basis.

**Theorem.** Universal exact Las Vegas linear comparisons are
equivalent to winning (1) at some fixed t > 0 on every such prior.
A solver gives the easy direction by taking D to be all actual
losers and C empty. Their number is at least n/8. The converse
below also works with an arbitrary auxiliary problem in place of
the contraction. In particular it allows switching techniques within
a run. Structural work may be exponential.

For a small example use rank three uniform on six labels with
a < x, b < x, b < y, c < y. No label has known membership.
Take C = {z}, the sixth label. In the rank-two contraction both
x and y lose. Four comparisons earn one before costs. See the
[majority example](../certificates/MAJORITY_CORE.md) for the same
configuration. The point here is the absence of a minimum batch size.

There is a limit to the uncertainty about D. At most r(C)+z of its
labels can be original winners. All r(E)−r(C) projected winners
lift, leaving only r(C) original winners unaccounted for. See
[the displacement lemma](../../LinearMatroid/PaidTrees.lean).

For a tight example take U(7,14), five seeds C, six targets D, two
labels a,b and one spare. Learn only that a and b are cheaper than
every target, using twelve comparisons. All six targets lose after
contraction. **At least one must lose originally**, yet any five
can win together by placing them just after a,b. Even a can lose
by placing the seeds, the spare and b first. No label has determined
membership. The surplus gain is one before costs.

[Paid trees](PAID_TREES.md) extends this test to short lists of
unknown blockers and gives a converse using budgets on comparison
posets.

## A more general move

Write s(M) = 2r(M) − |M|, allowing negative values. Orient the
current input for minimisation. On each move we may ask exact
optimisation questions on matroids on subsets of the current keys,
with total size Q. Their answers are charged. We simulate them by
recursion below. We may name winners I and then specify **any**
matroid N on a proper subset of the current labels disjoint from I.
An empty successor is allowed. An unchanged problem with no reports
is also allowed as abstention. With G and F the current and successor
optima, put e = |I outside G| + |F outside G|. Seek positive expected

    b|I| + s(N) − s(M) − Ke − (b+1)Q − tc.                    (2)

In particular one can propose a union of smaller problems as a
direct sum. Only their joint optimum matters for the penalty.

For (1) use I empty and N = (M/C) deleting D. Let l be the rank
lost upon deletion. Of the winners in M/C, all except the z removed
ones persist. Thus l ≤ z and N has z−l new winners. Winners before
deletion lift to G by contraction. Consequently

    s(N) − s(M) = |C| + |D| − 2r(C) − 2l,
    2l + K|F outside G| ≤ Kz.

This comparison is pointwise. In later moves the wrong new winners
are only charged once, even when one is used many times internally.

## Cases we get for free

Work on every current problem with s(M) ≥ 0. We allow shrinking
moves of identically zero score with no expense, which go to
strictly smaller instances regardless of the order.

* A nonempty proper X with 2r(X) ≤ |X| can just be contracted.
  This never decreases surplus and all remaining winners lift.
* For a bounded circuit find its maximum and delete it. It loses,
  so the gain is one before costs. For a bounded cocircuit take its
  minimum as I and contract it. This gains b−1 before costs.
  These moves include loops and coloops.
* Suppose some nonempty U of size m has dual rank h ≤ (1/4−1/b)m.
  Work on L = M/(E−U), of corank h. Sample the reversed dual of L
  at rate 1/2, pay for the exact restriction optimum, and run
  [Karger filtering](../sampling/SAMPLE_CUT.md). All rejections are
  winners of L and hence of M. Take them as I and use M/I as N.
  A zero return can abstain. We have E|I| ≥ m−2h and E Q = m/2.
  The expected score before ordinary comparisons is at least

      (b−1)(m−2h) − (b+1)m/2 ≥ m/2.

  The ordinary comparison cost is O(m) in expectation. This also
  handles high total rank by taking U = E.

Decrease the common positive price t if needed. Thus outside the
test family we can always make a profitable move or shrink for free.

## From moves to an exact solver

Start on a nonempty problem in the orientation of rank at least
half. Reverse prices and dualise if necessary. Keep this orientation
through the following path. While the problem is nonempty and its
surplus is nonnegative, use a move on its current conditional law.
Continue on N, and ultimately report the union of all I in this
orientation. The answer of the replacement problem is never supplied
to the player unless purchased explicitly.

Use deterministic profitable experiments by averaging. Prune tests
constant on the support. An abstention either ends a branch of
probability zero or strictly decreases support size, since a
profitable experiment cannot just abstain. Count paid answers as
tests too. Non-abstaining moves decrease size. Hence this construction
is finite. Every path in the strategy tree starts with free shrinks
followed by a strictly profitable experiment at the latest on a
singleton, since free shrinks cannot end at the empty set.

If the final report has size q and f mistakes, f is at most the
sum of the local e's. Indeed later reports wrong about G are either
wrong about F or in F outside G. At each step the reports concern
distinct labels. Summing conditional expected scores, the surplus
terms telescope from a nonnegative initial surplus to a nonpositive
final one. Therefore with cumulative Q,c,

    E[bq − Kf − (b+1)Q − tc] > 0.

Translate the report back into original winner or loser bits. Force
these as in the [report game](REPORT_GAME.md) and repeat with a new
orientation on the remaining minor. Empty reports again require an
informative test after pruning. The final predicted mask has Hamming
error k at most twice the total number f of local report mistakes
by [batch forcing](BATCH_SPILL.md). Thus for every initial prior a
prediction tree achieves

    E[ (K/2) k + (b+1)Q + tc ] < bn.

Use finite minimax on this single joint bill. The game is finite
after pruning repeated tests on the original input, including paid
ones. This gives a randomised predictor satisfying the bill on
every order. Strict slack allows rational approximation.

Take one [fresh repair square](../repair/SQUARE_REPAIR.md) at rate
1/(8b). The expected size R of its recursive calls is at most
n/(4b) + 16b E k. The bill implies

    E Q + R ≤ (1 − 1/(4b)) n.

Indeed E Q ≤ n and twice the bill without comparisons plus
(2b−2) E Q ≤ (2b−2)n gives 4b E Q + 64b² E k ≤ (4b−2)n.
Add 4bR. Treat paid requests and repair calls as children of the
same exact solver. Draw the tree first with mathematical answers
and fresh randomness. The expected total size is at most 4bn,
hence the tree is finite almost surely. Executing it in dependency
order gives the exact result. The expected comparison bill is
O_b((1+1/t)n), including the ordinary linear repair work.

## An additional promise about the actual order

For a fixed ε > 0 we may restrict the test further. Write
d(P) = 2r(P) − |P| on true cheap prefixes. It suffices to play on
priors satisfying

    E max_{prefixes P ⊆ T} [d(P) − d(T)] ≤ εn.                 (3)

Indeed otherwise expose a grid of prefixes of mesh at most εn/4
by linear selection at fixed resolution (sort bounded cases).
The largest drop between two grid points has expectation above
εn/2 since d changes by one per label. Cut into consecutive
slices at grid boundaries, contracting all preceding labels in
each slice. Their greedy answers concatenate exactly to G. Use
as N the direct sum of just the slices of nonnegative surplus,
abstaining if none was dropped. Its gain is the sum of the downward
steps, at least that largest drop. This pays for the grid at small
enough t. It uses the general move in the proof, so the player on
the remaining priors may still use just (1).

In the balanced case the endpoints both have d = 0 and strictness
gives d ≥ 0. Thus (3) bounds expected maximum prefix excess.
In contrast to the [flat winner game](FLAT_GAME.md), (3) is a
prior average and the rank need not be exactly half. The new freedom
is to pay for progress through a projection without finding winners.
No general winning strategy is known.

[Lean](../../LinearMatroid/SurplusGame.lean) checks the greedy
projection damage, propagation to later reports, telescoping over
mixtures and steps given the score bounds, the half-sample estimate
and the combined recursion budget. The strategy construction,
minimax, sampling and calls to earlier algorithms are written proofs.
