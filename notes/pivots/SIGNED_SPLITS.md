# Split changes can cancel in both bills

[Shared exceptions](SHARED_EXCEPTIONS.md) bounds all ordinary flips together and restores local prediction hardness throughout a public refinement.

[Packet thresholds](PACKET_ENERGY.md) show the signed budget can grow as n log log n even with almost no odd labels and fair, informative comparisons at every step.

The [balanced split criterion](SPLIT_CREDIT.md) charged every change
of a membership bit at every split. Here is a different sufficient
condition for expected linear comparisons. It permits superlinear
total changes. The two bills use different kinds of cancellation.

* For **prediction**, count labels whose bit changes an odd number
  of times at splits. More generally forecast that parity and count
  only wrong forecasts.
* For **comparison cost**, sum the signed conditional changes of
  each membership probability over splits before squaring. We
  restart this sum occasionally to handle erroneous fixings.

The criteria concern a policy on a known prior, with unrestricted
structural work. We have not found a policy meeting them on all
priors. Below we give binary examples separating the charges on
a prescribed traversal.

## A sufficient target

Use a fixed comparison price 1/R on all sizes. Start with any law
on strict orders and run the recursion to completion. The allowed
actions are comparisons, ordered splits into ordinary slices, and
batches of guesses that are then forced on the current minor. Always
measure local membership just before the action. Use the current
transcript to choose each action. Write c for expected comparisons
divided by R, e for expected total local guessing errors and J for
the **expected signed decrease** in the sum of bit variances during
all actions except splits. Include a frozen bit as a constant with
variance zero. Require

    2c + 4e ≤ 0.08 n + 0.001 J.                                 (1)

This is automatic for the [earlier cleanup](SPLIT_CREDIT.md#one-budget-for-each-inherited-law)
since the empty policy is available and n labels are guessed. One
can work with the full transcript, or for separate children with
their path transcripts, ignoring sibling results throughout. For
each label the information used must increase along its own path.

For one label let p be its conditional probability of local membership.
At a split record d = p_after − p_before. It is computable without
observing the new membership. In the first child it is nonnegative,
in the second nonpositive. At a forcing batch similarly record f.
Use the posterior on the same transcript on both sides of each
such action. Form consecutive segments for this label by ending a
segment immediately after the sum of |f| in it first reaches one,
then starting afresh. End the last segment when the label is frozen.
No restart depends on hidden outcomes. Define

    B = E Σ_{labels and segments} (Σ_{splits in segment} d)².

Call P the expected number of labels of odd split parity, ignoring
changes at forcing batches. We may instead take P to be the expected
Hamming error of any forecasts of these parities made from the
available transcripts at no extra comparison cost.

**Claim.** If for every matroid and prior we can achieve (1) and

    B ≤ n,       P ≤ 0.12 n,                                    (2)

then the general Las Vegas linear comparison conjecture follows.
There is no restriction on the sum of absolute split displacements.
The same conclusion holds for any fixed B ≤ Cn by decreasing the
coefficient 0.001 in (1) to 0.001/max(1,C). This changes the
price tests defining cleanup. In particular one cannot vary that
coefficient after seeing how an existing policy performed.

## Comparison cost

On a comparison let u be the change in p. The local optimum being
measured stays fixed, so u has conditional mean zero. Expected
variance drop equals expected u². Let V sum these expected squares
over labels and comparisons. At a forcing batch the lifted mask
changes on at most twice the number of local errors, including
[spill](../prediction/BATCH_SPILL.md). Conditional expectation and
the Lipschitz property of x(1−x) on [0,1] give

    E Σ |f| ≤ 2e,        J ≤ V + 2e.

Hence the expected number of segments is at most n+2e. In each one
the sum of |f| is at most two since a single absolute jump is at most
one. Within a segment put M = Σ u and A = Σ d. Telescoping gives

    M = p_end − p_start − A − Σ f,        M² ≤ 18 + 2A².

Crucially **V equals the expected sum of the segment M²**. Expand
the running square at every comparison. The linear term has mean
zero since the running sum since the last restart is already known.
At a restart book the square and reset to zero. This works with
adaptive stopping and interleaving. We may take finite policies,
pruning repeated comparisons and requiring genuine splits and
nonempty forcing batches.

Consequently

    V ≤ 18(n+2e) + 2B,
    2c + 3.962e ≤ 0.098 n + 0.002 B.                            (3)

Without any intervening comparisons, the split jumps in a run of
splits telescope exactly. With comparisons, the signed sum can be
large. Bounding the actual endpoint probabilities alone would miss
that problem.

## Prediction

Return the frozen guess XOR the forecast of split parity at each
label. The all-zero forecast just returns the guesses. Along any
path the original bit XOR the frozen guess is the parity of all
changes, so the expected mistakes are at most P + 2e. The forecasts
never need to name which splits changed a bit. From (2) and (3),

    E mistakes + c/2 ≤ 0.171 n.

Apply finite minimax with comparison price 1/(2R), then round with
a small fixed loss and apply [ticket repair](../repair/REPLAY_LIMIT.md).
This proves the claim. In the original slack criterion even a large
number of *known* changes could exhaust the budget.

## Binary paths with almost complete cancellation

Let k ≥ 4 be a power of two. Use k^h positions indexed by h base-k
digits in lexicographic order, with two labels per position. Write
n = 2k^h. Use decreasing label order as the true order and refine
by the balanced binary tree of the digits, one bit at a time.
Initially the first label of each pair wins. A stage comprises the
log₂ k levels for a single digit.

At stage j, starting with j=1, use only positions with all previous
digits interior (neither 0 nor k−1). For each fixed choice of the
other digits these positions form a line of k pairs. Transfer one
win from digit i to i−1 for every i=1,…,k−1, at the split where
those two positions first separate. The transfer goes from right
to left and the donor precedes the recipient in the true order.

At an interior position use the **same label** for the two transfers.
The even boundary is processed first because its adjacent digits
differ at a more significant bit. If the earlier transfer sends a
win, use the first label. If it receives, use the second. Thus each
operation is legal and the pair ends unchanged. At digit 0 use
the second label to receive, and at k−1 the first to send. These
two endpoint positions never participate again. At any node the
transfers use disjoint endpoints. The [binary history construction](REFINEMENT_HISTORY.md#the-matching-test)
therefore realises the whole schedule on a single binary matroid.
At the final pairs use independent unit columns for designated winners
and zeros for losers before gluing the levels from the bottom.

Each active line changes 2(k−1) bits counting multiplicity, yet just
two bits finish changed. There are (k−2)^(j−1) k^(h−j) lines at
stage j. Hence

    odd labels = k^h − (k−2)^h,
    total changes = (k−1) · odd labels.

For h tending to infinity with h/k tending to zero, the first is
o(n) and the second is asymptotic to hn. Even the number of labels
**ever** touched is (1−o(1))n. Indeed a position with no endpoint
digits and both parities among its digits uses both labels. The
fraction excluded is at most 2h/k + 2^(1−h).

On the point prior with no comparisons and only correct guesses
after the last split, B equals the number of odd labels. This is
an accounting example. The input order is public, so an optimiser
could simply stop at the root. We do not assert that maximal-payoff
cleanup would choose this traversal.

## Checks

[Lean](../../LinearMatroid/SignedSplits.lean) checks the split parity
identity, final forecast inequality, conditional square identity,
segment bound, adaptive movement bound on finite rational trees and arithmetic of (3) through the minimax margin.
The probabilistic summation and general reduction are written proofs.
Run `python3 -B scripts/check_signed_splits.py` to reconstruct the
binary columns and verify every frontier by elimination on six small
instances. For k=32 and h=2 this checks 2,048 labels, 3,844 changes,
1,504 distinct labels touched and 124 odd labels.
