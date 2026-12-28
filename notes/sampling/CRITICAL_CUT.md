# Local tests for a minimal counterexample

Use the [comparison value](../structure/CORE_PRODUCT.md) Q. Call a matroid M on
n labels A-critical if Q(M) > An and every proper minor costs at
most A per label. Take A a positive integer. If a minor-closed class
has no uniform expected linear bound, it contains such matroids
for every A. Use strict orders, free structural work and Las Vegas
algorithms throughout.

Three consequences apply to **every** A-critical matroid.

* Every small set is nearly independent and nearly coindependent,
  quantitatively at all sizes where the available comparison rate
  is small compared with A. In every fundamental graph, small
  neighbourhoods have to expand by a large factor.
* Every subset has rank and dual rank at least (1/4 − O(1/A)) times
  its size. Near equality forces almost full rank and almost maximal
  comparison cost simultaneously on random halves of the subset.
* Under any hardest order distribution, even a hindsight choice of t
  disjoint intervals, subsets inside them, and polarity separately in
  each interval, has expected total quarter-rank deficit at most
  O(n log₂(2At)/A). This supplies a sufficient condition for linear
  comparisons using just ranks and quantification over orders.

The last bound concerns slices after contracting preceding labels.
It does not follow by applying the second bound to M, since its
proper minors need not be critical.

## 1. Credit for a decision

Fix a hardest prior as in [the product argument](../structure/CORE_PRODUCT.md).
Write g = Q(M) − An > 0. Run any adaptive experiment, taking C
ordinary comparisons and invoking exact solvers on proper minors
or their duals of total size W. Suppose it fixes F distinct labels
correctly as in or out, on **every** input and run. Then

    A E F + g Pr[F > 0] ≤ E C + A E W.                         (1)

Instead of A times the size one may pay the actual expected cost
of an oracle. All expectations include the hardest prior and coins.
For a proof contract the fixed winners and delete the fixed losers.
Finish with a fresh solver at rate A if F > 0, or at cost Q(M) if
F = 0. The full algorithm costs at least Q(M) under this prior.
Cancelling the residual bills gives (1). The same prior works for
all experiments, including ones designed with knowledge of the prior.

In particular every circuit and cocircuit has at least A+2 elements.
Finding its maximum or minimum fixes a label at cost size minus one.

## 2. Expansion up to the scale of cheaper solvers

Let U have size m. Solving M|U rejects m−r(U) labels globally.
Apply (1) and repeat on the reversed dual. Thus

    A(m−r(U))  ≤ Q(M|U),
    A(m−r*(U)) ≤ Q(M*|U).

The inequalities are strict if the left side is positive. Write L(m)
for an upper bound on the per-label comparison cost on m labels,
in both polarities. One may use mergesort or the much smaller
[FLOOD bound](../general/FLOOD.md), or a special solver. Consequently

    λ(U) = r(U)+r*(U)−m ≥ (1−2L(m)/A)m.

There is also a rank bound for partial neighbourhoods. Fix **any**
basis B, let X be outsiders and D a subset of B. For m = |X|+|D|,

    r(D ∪ X) − |D| ≥ |X| − m L(m)/A.

In particular if D contains all fundamental neighbours of X, the
left side vanishes. Thus the actual neighbourhood D satisfies

    L(m) |D| ≥ (A−L(m)) |X|.

The dual gives the other side of the graph. For instance on every
scale m where L(m) ≤ A/10 a one-sided set with closed neighbourhood
of size m has at least nine times its size in neighbours. The
rank statement also applies to any partial choice of D. It bounds
the rank still available after contracting D, without assuming a
graphic or linear representation.

Equivalently, the absence of such expansion at a cheaper scale tells
the algorithm where to make progress. Solve on X and its neighbours,
remove at least |X| labels and repeat on the residual minor whenever
the test still applies.

## 3. A restriction close to quarter rank must have hard halves

Use either polarity. Fix a proper nonempty U of size m. Draw a
uniform subset S of U, solve the restriction to S and apply the
[Karger filter](SAMPLE_CUT.md) to U. All rejections are global.
Write c for a universal bound on expected filter comparisons per
label, including any scan. Write

    D = E [A|S| − Q(M|S)] ≥ 0.

There are m−2 E r(S) expected rejections, for every weight order.
The comparison cost is at most cm + Am/2 − D. Therefore

    2D + 4A E[r(U)−r(S)] ≤ 2cm + A(4r(U)−m).                (2)

For U = E the same inequality holds if the full-mask discount is
set to zero. Handle that branch by solving M and fixing **all**
labels. Its extra cost g is covered exactly by the progress term
in (1), and counting only its rejections weakens the result.
This convention applies in the dual too.

In particular r(U) ≥ (1/4 − c/(2A))m. If along any critical sequence
A grows and r(U)/m approaches 1/4, then D = o(Am) and
E[r(U)−r(S)] = o(m). Here m grows by the circuit bound. With high
probability |S| = (1/2+o(1))m, the rank density on S is 1/2+o(1)
and Q(M|S)/|S| = (1−o(1))A. The same holds simultaneously on the
complementary half by a union bound. These are statements about
the unweighted matroids, with no endpoint assumption on the rank
of M. Compare the [paid density argument](../prediction/PAID_DENSITY.md) for
a different hardness measure and stronger prediction conclusions.

## 4. Even hindsight interval choices have a budget

For a matroid N define a computable, nonnegative score

    d(N) = max over X and either polarity R = N or N*
           of |X| − 4 E r_R(S),      S a uniform subset of X.

The empty set is allowed. This dominates the analogous score with
r_R(X) in place of the mean rank. For an interval I of a weight
order let N_I be the restriction to I after contracting everything
strictly cheaper than I. Let V_t be the maximum sum of d(N_I) over
at most t disjoint intervals. Both the intervals and their internal
witnesses may depend on the **entire** hidden order.

**Theorem.** For every t ≥ 1 and integer b ≥ 1,

    E V_t ≤ O(n log₂(2b)/A) + 2t floor((n−1)/b).              (3)

The constant is absolute. Set b=At for the introductory bound.

First reveal at most b consecutive buckets, each of size at most
ceil(n/b), by balanced multiselection in O(n log₂(2b)) comparisons.
If b ≥ n use singletons. Maximise the score on disjoint intervals
with endpoints on bucket boundaries. This is free since ranks and
all subsets in the averages are available. In each selected interval
choose the maximising polarity and X. Run the half-sample filter
on X in that slice, reversing weights for the dual. The slice
optimum agrees with the global optimum there, by greedy. Rejections
in each oriented restriction therefore give distinct global decisions.

Expected decisions minus paid labels in each interval equal

    |X| − 2 E r_R(S) − |X|/2 = d(N_I)/2.

Conditioning on the buckets is legitimate because the sampling coins
are fresh. As in (2), if a paid set could be the entire input use
the full solve and charge g against progress. The total filtering
overhead is at most cn. Thus (1) bounds the expected score of the
best aligned intervals by the first term of (3).

Finally shrink every hindsight interval to the whole buckets inside
it. At most 2(ceil(n/b)−1) labels are lost per interval, including
when it disappears. On the remaining labels this contracts the
discarded cheap end and deletes the discarded dear end. In the
opposite polarity these operations switch. Either way couple the
old uniform sample to its intersection with the retained witness.
Its new rank can only decrease. Hence the score drops by at most
the number of lost witness labels, proving (3).

For example one may take t = 2^floor(√A) with expected total score
o(n). The maximum is inside the expectation, so this controls all
these competing interval choices on the same typical input.

## 5. A test for an entire class

Suppose some fixed t and δ > 0 work for every sufficiently large
member of a minor-closed class. Require that **every order** has
at most t disjoint intervals witnessing total score at least δn.
Then the class admits exact expected linear comparisons. Otherwise
take A-critical members with A tending to infinity and contradict
(3). This suffices even using only |X|−4r_R(X) for the score.

There is a direct algorithm too. Take b ≥ 4t/δ and run the aligned
procedure. It earns at least δn/4 expected decisions net of paid
labels on each input. Recursively solve the paid problems and the
remaining minor, using duality as needed. The expected total child
size is at most (1−δ/4)n. To ensure strict decrease, if the sampled
problem would be the entire input, skip that draw and redraw the
whole experiment on a fresh set of masks conditioned on avoiding
this event. This only improves the net bound since the skipped
draw would earn at most zero. If no decisions are obtained the
residual call itself may still have size n. Restart in that case,
keeping the cost of the paid calls in the accounting. The probability
of progress is at least δ/4 each attempt. Summing the geometric
retries or truncating the recursion by depth proves the linear bound.
For recursion on duals the test still applies by reversing the
order, which dualises each slice. Bounded-size inputs use sorting.

The half-sampling criterion alone cannot work on the whole class. For example
order each parallel pair consecutively in a direct sum of pairs.
Every slice consists of intact pairs and at most two singleton ends.
An intact pair contributes no positive score in either polarity
even for a partial witness, so V_t ≤ 2t. That instance is easy by
direct comparisons. The unresolved task is to find a productive
step when the rank tests and all the cheap local solves fail together.

## 6. Combine sampling and cheap solvers in hindsight

There is a stronger version that handles the pair example. Fix any
recognisable restriction-closed family of matroids with a uniform
linear comparison solver, for instance laminar matroids. Inside
each interval allow arbitrarily many disjoint witness sets X. Choose
the orientation R and the method separately on each set.

* Take the half-sampling score above, or
* choose any family member H on X such that R|X is a quotient of H.
  Score twice the nullity of H.

Indeed solve H. Every rejection in H remains a rejection in R|X and
then in R. This earns half the score in certified labels with no
paid calls. The quotient requirement just says that an element
spanned by a set in H is spanned by the same set in R|X. One may
also simply take H = R|X whenever it belongs to the family.

The key is that **trimming preserves the option**. Keep the restriction
of H to the surviving witness. The oriented slice may have changed by
contractions outside the witness, but these only add span relations.
So the restricted H still works, even if the new slice restriction
itself is outside the solver family. Its nullity drops by at most the
number of discarded witness labels. As the witnesses are disjoint,
the total loss is at most twice the number of trimmed labels, with
no dependence on the number of witnesses. Thus (3) holds for the
stronger maximum with 4t in place of 2t in its last term and a
constant depending on the solver. The direct algorithm uses b ≥ 8t/δ.
Every new choice can be found by finite unweighted search.

In particular on a hard sequence, even knowing the whole order to
choose the intervals and the cheap lifts cannot yield linear total
nullity at t = 2^floor(√A), with high probability. A general solution
would follow if for some fixed family, t and δ the combined test
always earned δn on sufficiently large instances. We do not know
such a family.

[CriticalCut.lean](../../LinearMatroid/CriticalCut.lean) checks the credit
arithmetic, rank and neighbourhood deductions, half-sampling
inequality using the rank-axiom sampling identity, and rank and score
inequalities for trimming. Minimax, the comparison algorithms,
interval selection, lift extension and asymptotics are written proofs.
