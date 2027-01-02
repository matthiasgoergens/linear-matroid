# Send samples two stages ahead

[Two quotient filters](MATRIX_REPAIR.md) lower the coefficient to 4 for representable matroids under the same block condition.

[Three copies of every future cut](CUT_COPIES.md) proves sharpness of the separate one-step cut charges for given blocks, even with sparse sampling.

The four sample calls together can duplicate a future cut. The
remaining call on the unresolved labels can only preserve it.
We can use this asymmetry simply by **choosing a different block
size for the two kinds of call**.

For a matroid M on n labels let K(b) be the minimum over partitions
into blocks of size at most b of the maximum of

    λ_M(X) = r(X) + r(E−X) − r(E)

over unions X of whole blocks. Write H(b) = 1 + log* b. Logs are
binary.

**Theorem.** Exact minimum basis optimisation takes expected O_C(n)
weight comparisons on every input order if, for 2 ≤ b ≤ n,

    K(b) ≤ C n / [H(b) · 2^√(24 log₂ H(b))].

This relaxes the [previous condition](DIAGONAL_REPAIR.md) by
replacing 4√log₂ 3 ≈ 5.036 with √24 ≈ 4.899. The ratio of the
two allowed bounds grows without limit as H grows. Structural
search is free and ties are resolved by public label order.

As before, H can be replaced by any nondecreasing rate R starting
at one with bounded successive ratios, provided a solver on m ≤ b
labels uses expected O(m R(b) log₂(2R(b))) comparisons. For H
use the [general bound](../general/FUTURE_TREES.md).

The profile classes are strictly different, even on connected
matroids. Write F(h) = h · 2^√(24 log₂ h) and take the uniform
matroid on n labels of rank r = floor(n/F(H(n))). Every cut costs
at most r, so the new condition holds with C = 1. At b = floor(n/2)
every partition has a union with size between n/4 and 3n/4, by
adding blocks until reaching n/4. For large n both shores have
rank r, so K(b) = r. Since H(b) differs from H(n) by at most one,
the previous condition fails for every fixed C as n grows.
Ordinary selection already solves this example. It separates the
hypotheses, without claiming a new algorithm for uniform matroids.

## The algorithm

Choose optimal root partitions at sizes b_j in advance. At stage
j trace that partition onto the current minor, possibly dualised.
Run [the four filters](DIAGONAL_REPAIR.md#1-filter-all-four-pools)
at rate p_j. Recurse as follows.

* Solve each of the four sample problems at stage **j+2**.
* Use their answers to certify winners and losers. Contract the
  winners, delete the losers and solve the residual at **j+1**.

Start at zero. A call at or past the terminal stage uses the
direct solver. Stage numbers specify parameters, so the stage
j+2 calls can finish before the j+1 call starts. Correctness is
unchanged because each recursive answer is exact.

For a fixed root test set X let C_j be the sum of its traced
connectivities at stage j in the realised tree. The two diagonal
pairs each cost at most the parent cut, and the residual costs
at most that cut. Thus

    C₀, C₁ ≤ λ_M(X),     C_{j+2} ≤ C_{j+1} + 2C_j.

Induction gives C_j ≤ 2^j λ_M(X). Averaging over fair unions of
the b_j blocks [as before](DIAGONAL_REPAIR.md#2-keep-the-test-cut-fixed)
bounds the sum of the local maximum cuts by 2 · 2^j K(b_j).
This holds for every realised tree, even if the partitions at
successive stages are unrelated.

Let W_j be expected total size at stage j. Let S_j and T_j denote
expected outgoing sample and residual sizes from that stage. The
split on m labels and a cut of value k sends at most p_j m and
4k/p_j labels respectively in expectation. Apply these conditional
bounds upon entering each call, then sum over potential calls.
The fixed-cut bound holds pointwise, so we need no independence
between stages. We obtain

    S_j ≤ p_j W_j,       T_j ≤ 8 · 2^j K(b_j)/p_j,
    W₀ = n,  W₁ ≤ T₀,    W_{j+2} ≤ S_j + T_{j+1}.

## Choosing the parameters

Set

    x_j = ceil((j+√j)²/6),       A_j = 2^x_j,
    d_j = 2 A_{j+2}/A_j,         p_j = 1/d_j,
    y_j = x_{j+1}+x_{j+2}−x_j+j+5.

Take the largest b_j ≤ n with R(b_j) ≤ max(1,A_j/(j+1)^6).
Stop at the first J with b_J = n. Such a J exists. Use b_J
also at J+1, the only possible overshoot.

At each nonterminal stage K(b_j) ≤ B 2^(−y_j) for B = O_C(n)
chosen at least n. Indeed for large j the bounded ratios give
log₂ R(b_j) = x_j − 6 log₂(j+1) + O(1). Hence the log of the
denominator in the hypothesis is

    x_j + 2j + 2√j − O(log₂(j+1)).

For a = 1,2 we have x_{j+a}−x_j = aj/3 + a√j/2 + O(1),
by expanding the square. Thus y_j = x_j + 2j + 3√j/2 + O(1).
The spare √j/2 absorbs the logarithmic loss. Use K ≤ n at the
finitely many early stages.

Now W_j ≤ B/A_j by induction. Indeed

    A_{j+2} S_j ≤ A_j W_j/2,
    A_{j+1} T_j ≤ 2^(y_j−1) K(b_j) ≤ B/2.

Terminal calls have zero outgoing mass. The comparison cost
at stage j is O(W_j R(b_j) log₂(2R(b_j))), summable to O_C(n)
because x_j = O((j+1)²). The overshoot costs at most the same
upper bound as stage J since A_{J+1} ≥ A_J.

## Can more elaborate schedules improve the coefficient?

Here is a precise limit for one way of accounting. We even allow
the entire sequence of earlier sample and residual choices to
determine the next rate. The restriction is that the proof must
budget for both outgoing bounds in full at every step.

Consider an infinite binary tree of histories. One edge S bundles
all samples and one edge T represents residuals. A history u of
length j with h sample edges has cut multiplier 2^h. Assign it a
positive normalised size budget v(u), precision y(u) ≥ 0 and rate
0 < p(u) ≤ 1. Start with v(empty) = 1. Require

    v(uS) ≥ p(u) v(u),      v(uT) ≥ 8 · 2^(h−y(u)) / p(u).

Here 2^(−y) plays the role of K/n. For L ≥ 0 charge a node

    v(u) · max(1, 2^(y(u)−L√y(u))).

This is a relaxed price for using the profile with coefficient L.
Indeed if y = log₂ R + L√log₂ R then y−L√y ≤ log₂ R.
We omit the logarithmic overhead of the local solver.

**Accounting theorem.** Even bounded total charge *per depth*
requires L ≥ √24. At equality the sum over the entire tree can
be finite.

For sufficiency take t = j+h, v(u) = 2^(−j−x_t), y(u) = y_t,
p(u) = p_t from above. Both outgoing inequalities are equalities.
Since √(24 y_t) ≥ 2t+2√t, summing over the 2^j histories at
depth j costs O(2^(−√j/2)), which is summable.

For necessity pick a uniform random history at each depth by
tossing a fair coin at every branch. Put

    s_j = E[−log₂ v] − j,     w_j = E[y].

The subtraction of j accounts for the number of histories.
Multiplying the two child inequalities eliminates p. Taking logs,
averaging and using E[h] = j/2 gives

    w_j ≥ 2s_{j+1} − s_j + 3j/2 + 5.

If each depth costs at most 2^b, apply concavity of log to the
charge multiplied by 2^j, and concavity of square root to y.
This gives z_j = s_j+b ≥ 0 and w_j ≤ z_j + L√w_j. Consequently
√w_j ≤ √z_j + L and

    2(z_{j+1}−z_j) + 3j/2 ≤ L√z_j + L².

Suppose L² < 24. Fix 0 < g < 24−L². Multiply by 16j and use
16jL√z_j ≤ 64z_j + L²j², obtained by squaring 8√z_j−Lj.
For all sufficiently large j this yields

    32j z_{j+1} + g j² ≤ 32(j+2) z_j.

Thus z_j/[j(j+1)] decreases at each step by at least
g j/[32(j+1)(j+2)]. That series diverges, contradicting
nonnegativity.

This is a limit on the stated infinite budgeting problem. Actual
children can be smaller, and an algorithm may stop on easy minors
or exploit correlations between cut size and sample size. In
particular this gives **no comparison lower bound** for matroids.
The next useful target is a better joint estimate for the children.
Even the half-rank uniform matroid still violates the profile at
intermediate scales despite admitting linear selection.

## Verification

[Lean](../../LinearMatroid/JumpRepair.lean) proves the fixed-cut
recurrence bound and the full volume induction with denominators
cleared. The [averaging lemma](../../LinearMatroid/DiagonalRepair.lean)
now accepts an arbitrary multiplier. Lean also checks the tangent
and descent calculations over rationals. The sampling argument,
asymptotic estimates and real-valued accounting proof are written
proofs.
