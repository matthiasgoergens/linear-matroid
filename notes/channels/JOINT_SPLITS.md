# Information in a full-rank prefix

Consider the [stopped-path algorithm](STOPPED_PATHS.md) under a prior.
At a node with m labels let G be the current true minimum basis and
A its random cheap prefix at the requested boundary. Work conditional
on the client history immediately before the split. Write

    T = H(A),    i = I(A;G),    p = E 1_G,
    f(S) = r(S) − p(S),         Q(S) = Pr[|S ∩ G| = r(S)].

Here Q uses the node prior with S held fixed. Since G fills A to
rank, conditioning on A=S puts G on an event of probability Q(S).
Relative entropy against the original law is therefore at least
log₂(1/Q(S)), by conditioning the reference law on that event.
Consequently

    E log₂(1/Q(A)) ≤ i.                                       (1)

The comparison algorithm below can exploit any information about
the **joint** answer, even when marginal movements are tiny.

## Accounting for changes to the correct answer

Use L=1+log₂ n and b=log₂(2L). Across all nodes of any such run,

    ∑ E i = O(nb).                                             (2)

Keep the joint entropy of the current true answers of all pending
minors given the client transcript. Initially it is at most n.
Revealing A saves at least i on average by data processing. Learning
additional comparisons cannot increase expected entropy. The two
ordinary ordered children are just restrictions of the residual
optimum once the split is known.

Only erroneous fixings can create new information. Given the
transcript after local comparisons, restrict the old answer to
the free labels. XOR it with a correction mask D to obtain the
new answer there. By [one-fixing](SCORE_WINDOWS.md#a-sharper-consequence-for-arbitrary-matroids),
|D| is at most the number of wrong fixings. The entropy increase
is at most the conditional entropy of D, even with arbitrary
correlations to other nodes. Pad D to m bits. Charge it the
cross-entropy against independent bits of probability 1/(2L),

    E |D| b + m log₂(1/(1−1/(2L))) ≤ E |D| b + 2m/L.

The sum of m is O(nL), and each label is fixed at most once.
This proves (2), including runs with approximate local answers.
Without mistakes the budget is n.

A second version has a linear budget even with mistakes. Pass the
pending answer bits through independent binary symmetric channels
with crossover 1/4, hidden from the algorithm. Use entropy of the
resulting noisy vector. For a change from U to V on the free bits
the increase is at most log₂(3) E dist(U,V). Indeed the noisy U law
has probability ratio at most three across a cube edge by mixing.
Evaluate its negative log density on noisy V instead, coupling the
two with identical flips. Cross-entropy bounds the new entropy.
Thus ∑ E I(A; noisy G)=O(n). This version does not directly give (1).

## A test for when the split entropy is affordable

Here is a local condition using only the law of bases. At a node
suppose for every possible prefix S at this split

    f(S) ≤ K log₂(1/Q(S)).                                    (3)

For example K=1 suffices if, for each such S, its deficit under a
fresh G is distributed as a sum of independent indicators. Indeed
the probability that all vanish is at most exp(−f(S)).
It suffices throughout to assume the averaged inequality E f(A)≤K i.

Use the following rule in addition to the usual variance test.
If T≥m/L, put B=log₂(2m/T). When

    E f(A) ≤ c T/B³,                                          (4)

predict Ω(T) labels at cost O(B) per predicted label and expected
error at most δ/2 per label on average. To see this, run the
[random epoch argument](RANDOM_EPOCH.md) with a **synthetic**
prefix drawn independently of the actual order. Keep the actual
winner law fixed at p throughout. The first four discards use
only mask entropy. In each epoch the mean conditional slack is
exactly E f(A) by averaging, even with the extra reveals. Thus
the fifth discard costs O(∑_{l≤O(B)} (l+1)² E f(A))=O(B³ E f(A)).
For small c the same conclusion follows. No actual mask observation
is needed for prediction. Ignore the already requested split answer
until the predictions are fixed, then use it on survivors.

At nodes satisfying (3) where (4) fails we have T=O(K b³ i).
By (2) their total entropy bill is O(K n b⁴). Nodes satisfying
(4) cost O(n) bits together by disjointness of the predicted sets.
Thus if (3) holds throughout for fixed K the distributional
predictor costs O(n b⁴), including sorting and the final intervals.
This is a sufficient condition on the encountered priors. A fixed
matroid class would need a uniform guarantee over priors and minors
to invoke minimax and exact repair.

In particular for hardness at the scale n√L in the sense of
[the stopped-path test](STOPPED_PATHS.md#where-a-tight-example-must-spend-entropy),
even after adding this rule, a positive fraction of node volume must
have simultaneously

    T = Θ(m/√L),       g = Θ(m/L),        i = O(m b/L),
    E f(A) = Ω(m/(√L b³)).

Indeed remove the nodes with i>C m b/L from the middle regime.
Their expected volume is O(nL/C) by (2), so a sufficiently large
constant C preserves positive volume. The slack lower bound follows
from failure of (4). In particular the ratio of mean slack to joint
information there must grow at least as √L/b⁴.

## Why joint information alone cannot bound the slack

Take three groups X,Y,Z of 2d elements each. Impose upper quotas
d,d,2d and total rank 3d. Flip a fair bit to choose A=X or A=Y.
Independently flip an exceptional coin of probability h. Normally
take d uniform elements independently from each group. Exceptionally
take d uniform elements of A and all of Z. Call the result G.

These are real greedy instances. Put A first with its winners first,
then the remaining winners and finally everything else. The d winners
inside A exhaust its quota and G is a basis. All weights can be strict.
All membership marginals lie between (1−h)/2 and (1+h)/2.

    T=1,    i=h,    g=d h²/4,    E f(A)=d h/2,    Q(A)=1−h/2.

Indeed G reveals the exceptional coin, and only in that case does
it disclose the fair bit. The 4d coordinates of X,Y move by h/4
in either direction. A fresh basis misses d places exactly when
exceptional with the opposite bit.

Take h=1/d. This attains the quadratic variance scale with constant
slack, vanishing joint information and nearly fair marginals.
Independent copies add all four quantities, by putting all chosen
groups first. Even discarding a small constant fraction of bases
cannot erase the mean slack for many copies. Given a fresh basis
with k exceptional copies, its mean deficit against independent
masks is kd/2. For R copies with Rh large, k≥Rh/2 with probability
at least 1−4/(Rh) by Chebyshev.

This is a barrier to the proposed information inequality, not a
comparison lower bound. In fact in each copy the d cheapest members
of A are known winners once selected. The example points toward
using **which** quota contributes slack when deciding where to predict.

### Exactly fair marginals and exact median splits

For integer d≥2 and h=1/d, change the group sizes to 2d−1, 2d−1,
2d+2. In the exceptional case take a uniform 2d-subset of Z.
The quotas and the ordering rule are unchanged. The mean counts
are now d−1/2,d−1/2,d+1, exactly half the respective sizes.
The exceptional event is still recognisable. Slack is 1/2,
information is 1/d and g=1/(2(2d−1)), since the first two
groups move by 1/(2(2d−1)) per label.

Take an independent copy on the dual matroid with its order reversed.
The dual answer and prefix are the complements of the original
copy's answer and prefix. The dual rank formula preserves each
deficit under complementation. Concatenate the two prefixes and
then the two suffixes, preserving each local order. The resulting
prefix has exactly half of the 12d labels. Fairness persists and
the entropy, information, variance movement and mean slack double.

## Verification scope

[Lean](../../LinearMatroid/JointSplits.lean) checks the potential telescoping,
mixture inequality for the noisy channel, and arithmetic of the
counterexamples. The entropy arguments and matroid constructions
are written proofs. [Exact enumeration](../../scripts/check_joint_splits.py) checks
both variants at small sizes.
