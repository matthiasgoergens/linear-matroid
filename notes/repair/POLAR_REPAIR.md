# Repair by forcing the confident guesses twice

[The sharp error bound](CORNER_LINK.md) for the three-answer forecast is twice the minimum connectivity separating the forced sets. Lean verifies both directions.

For arbitrary matroids the following would suffice for exact Las Vegas
optimisation in expected linear comparisons. For each prior on strict
orders, spend expected O(n) comparisons leaving expected total posterior
membership variance at most **0.11554 n**. The constant in O(n) must
be uniform. Public tie breaks and free unweighted computation apply.

Equivalently one may supply a predictor of individual membership bits
by real numbers with this expected total squared loss. It may know the
prior. Conditional means are the best forecasts under squared loss.

The numerical change from the [chord limit](../prediction/GROUP_ROWS.md)
of 0.1155382613… is small. The mechanism is more useful. We get to
buy exact predictions on smaller problems for the **initial** guess,
even though the learner used repeatedly to train [ticket replay](TICKET_REPLAY.md)
has to do without those purchases. At the old limit the difficult
posterior has two kinds of labels. About four fifths have minority
probability close to 0.087, the rest close to one half. Solve a
minor keeping the uncertain labels and a few confident ones. Two
more solves release the two kinds of forced decisions separately.
Their answers can be combined very accurately precisely when
straightforward forcing would be expensive.

## A deterministic identity for three answers

Force C in and D out, disjoint, with remaining set A. Write G for
the true optimum. Use three answers in the true induced order

* H solves the remaining minor after contracting C and deleting D,
* K solves after contracting C alone,
* J solves after deleting D alone.

None of these answers includes a contracted label. On D and H use
K's membership bits. Everywhere else use J's. Let z be the number
of mistakes of this mask, e the number of wrong forced bits on C
and D, and s the number of changes on A between G and H. Then

    z + s + |C| + r(E) = e + r(C) + r(E−D).                 (1)

In particular z ≤ e−s even for dependent C or nonspanning E−D.
On A, both G and H lie between K and J pointwise by the greedy
predecessor test. Also K ⊆ G and G−D ⊆ J. On each label the
contribution to e−s−z is 1_C + 1_K − 1_J. Sum and use the ranks.
Thus **the errors made by forcing and the errors made by combining
the answers share one budget**.

## Two prediction games

Fix a size ceiling. Price ordinary comparisons at a > 0 small
enough that two uses of the assumed learner on at most n labels
and the linear comparison filters below together cost at most
εn in expectation, ε = 10⁻⁸. This a is independent of the ceiling.

Let V be the minimum expected bill for predicting an arbitrary mask
under a given prior. Pay one per wrong bit and a per comparison.
In the paid version also allow exact calls on minors at price
0.326 per input label. These are abstract requests for now.

We prove two bounds through every ceiling.

| game | upper bound on V per label |
|---|---:|
| ordinary comparisons alone | 0.174312 |
| paid requests allowed | 0.174303 |

In either case write d for the proposed bound, l = d/2. Suppose
some instance violates it. Choose one maximising the **additive**
gap V−dn among all priors and matroids through the ceiling. There
are finitely many relevant actions, orders and minors. Prune actions
whose outcomes are already known. The minimum over the finite
trees is continuous in the prior. The empty problem has gap zero.

In the following all counts, costs and variances are expectations
divided by this original n, including in smaller problems. The gap
lets us pass to **one** residual problem at a time. Its unnormalised
bill is at most d times its size plus the same maximum gap, so that
gap cancels in comparisons with the parent.

## The first learner

After running the learner let xᵢ be the posterior minority
probabilities, X their normalised expected sum, and B the normalised
expected sum of (l−xᵢ)₊. Then

    X ≥ d−ε,       2B ≤ ε.                                   (2)

The first uses the majority mask. For the second force all majorities
with xᵢ < l and predict the remaining minor at its value V. Each
wrong fixing costs at most one additional error on the remaining
labels by [batch spill](../prediction/BATCH_SPILL.md), or by (1).
Compare with the parent and cancel the gap. More generally (2)
holds after any experiment within this price budget.

For 0 ≤ x ≤ 1/2 the chord bound is

    (1/2−l)x + l/2 ≤ x(1−x) + (l−x)₊/2.                      (3)

By (2), the learner's variance bound w = 0.11554 must satisfy
w + ε ≥ d(3/4−d/2). This fails at d = 0.174312, proving the
unpaid result.

For the paid game use d = 0.174303 henceforth. Put labels with
xᵢ ≤ (l+1/2)/2 in L, and the rest in the uncertain core U.
Write L and U also for their normalised expected sizes. Let Δ be
the normalised expected sum of distances to the nearer of l and
1/2. The stronger inequality

    (1/2−l)x + l/2 + dist(x,{l,1/2})/5 ≤ x(1−x) + (l−x)₊

follows by factoring the quadratic gap on [l,1/2] and checking
[0,l] separately. By (2) and lL + U/2 ≤ X + Δ we obtain

    Δ ≤ 0.000018,      U ≤ 0.212.                            (4)

The polarities on L are now fixed by the first transcript.

## Where can the mistakes go?

Force any subset F of L to its predicted bits, chosen from the first
transcript and fresh coins. Use f for its normalised expected size.
Let e and s be normalised as above. Split s as s_U + s_L, according
to whether the changed unforced label is in U or L. We claim

    s_L ≤ 0.000087,      e−s ≤ 0.000037.                     (5)

In words, almost the entire displacement must reach the uncertain
core. This also controls the case when only some labels were forced.

To see this run the learner on the remaining minor under its
conditional prior. This is an experiment for the bound, and need
not be run when implementing the three solves. Write Y for its
total posterior minority mass and B' for its shortfall below l.
The parent can force F, then force all the new majorities with
minority below l, and use V on the one final residual. Thus

    2B' + df ≤ e + s + ε,      s ≤ e ≤ lf + Δ.

In particular (3) applied to the second learner gives

    (1/2−l)Y + l(1−f)/2 ≤ w(1−f) + B'/2.

Given both transcripts the original problem still has majority
error at least d−ε in expectation by (2). On L we can use the
first forecasts for at most lL + Δ errors. On U we can copy the
second forecasts, paying at most s_U additional errors. Of Y at
least l(L−f)−B' is already on L. Consequently

    d−ε−lL−Δ ≤ Y−l(L−f)+B'+s_U.

These inequalities give (5). In particular B' ≤ 0.000018005.
This comparison of two forecasts is what excludes spill into
other confident labels, even when errors would propagate through
many such labels before reaching U.

## Implementing the paid prediction

Independently retain each label of L with probability p = 1/50.
Force all other labels of L. Request H, then K and J using H to
filter both requests. The first volume is U+pL.

To compute K, restore the deleted labels D. Keep H and the restored
labels passing the insertion test against H. Old losers stay losers.
To compute J apply the same rule in the reversed dual, restoring C.
Only the complement of H in A is needed from A for this request.
The insertion tests cost expected linear ordinary comparisons by
the [four-corner filters](SQUARE_REPAIR.md#four-corners).

Let k count retained L labels disagreeing with their forecasts in H,
again in normalised expectation. Then

    k ≤ p(lL+Δ) + s_L.

A label predicted out passes the test when absent exactly when it
would win if retained with all other coins fixed. The dual statement
holds for a label predicted in. Thus the restored survivors cost
(1−p)k/p in expectation. Labels in A cost at most |A| across the
two side requests, in addition to the first solve. Writing P for
total normalised expected request volume gives

    P ≤ 2U + 2pL + (1−p)k/p.

By (1), (4) and (5) the combined forecast costs at most

    0.000037 + 0.326 P + ε < 0.174303.

This contradicts the positive gap and proves the paid bound. The
second learner was used only to prove (5). No comparison to a
posterior probability is a weight comparison.

## Converting both bounds to exact optimisation

Finite minimax turns each prior guarantee into a policy with the
combined expected bill bounded on every order. There is slack to
round the unpaid bound up to 0.174313 and the paid bound up to
0.174304. In particular both policies have linear expected ordinary
comparison cost, leaving exact requests as separate calls.

Use the [two-rate ticket calculation](REPLAY_LIMIT.md) with

    r = 2.53523,   α = (r+1)/(3r),   β = r+1.

For each fresh instance use the **paid** predictor once. Let Q
denote its total exact request volume and k its initial mistakes,
now in unnormalised units. The bill guarantees

    E[k + 0.326 Q] ≤ 0.174304 n.

Use only the **unpaid** predictor in training ticket replay on the
successive residuals. Allow the training error rate to rise to
0.174314. The first margin remains positive since

    2(r−1) · 0.174314 < r−2.

Choose the other replay losses sufficiently small as in that proof.
Starting with the inherited mask the ticket iterations have total
expected request volume at most αn + (β−α) E k. Including Q this
is bounded by

    [α + (β−α) · 0.174304] n < n,

since (β−α) · 0.326 > 1. The bound holds conditional on the initial
mask for the ticket portion with its actual error count. Each
iteration pays at least its constant-rate pilot in expectation, so
the total scanned volume is linear as well. Implement all exact
requests recursively. The uniform strict contraction makes total
expected volume linear and the tree finite almost surely. Every
completed run is correct by the ticket theorem. This separates the
two uses of prediction that shared one threshold in the earlier
accounting.

## Random group counts

The [priced group theorem](../prediction/GROUP_RISK.md) now works
with any fixed total squared loss coefficient **below 0.11554**.
For example 0.1155399 suffices. Choose a positive comparison price
small enough to fit the assumed linear cost in the gap. The theorem
then gives the individual squared-loss guarantee with expected
linear comparison cost. This statement allows any number of random
groups tending to infinity, however slowly.

We have no general algorithm achieving the required variance yet.
[Lean](../../LinearMatroid/PolarRepair.lean) proves (1) from matroid
rank axioms, the strengthened chord, the aggregate bounds (4) and
(5), the corrected three-request price and the two ticket margins.
The weaker chord is in [GroupRows](../../LinearMatroid/GroupRows.lean).
The posterior games, filtering implementation, minimax and full
recursive analysis are written proofs.
