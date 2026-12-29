# Bound the worst prefix after seeing the order

[Twelve bases](../prediction/TWELVE_BASES.md) turn the fractional prefix bound into a simultaneous guarantee for public integral references.

[Public buckets](PUBLIC_BUCKETS.md) gives a modified hard prior with one fixed balanced partition into a tower of buckets, correct after O(n/R) expected deletions.

On the [local record](../prediction/LOCAL_RECORD.md) at comparison price
1/R, write G for the true minimum basis, p for its membership probabilities
and f(A) = r(A) − p(A). Let Xⱼ be the first j labels in the actual order.
For R ≥ 2 and L = log₂(2R),

    E max_{0 ≤ j ≤ n} f(Xⱼ) = O(n L⁶/R).                           (1)

The [single cut estimate](TRACE_SLACK.md) gives O(n L²/R) with the
maximum **outside** the expectation. Here an adversary can inspect
all the weights before picking the cut. In particular (1) bounds the
expected number of exchanges needed to fill a prefix from an
independently drawn optimum, even when the cut is chosen using
the entire order and the prior before drawing that optimum. Indeed for each chosen A
the expected number is f(A), by basis augmentation.

## Many hindsight choices after approximate decomposition

Spend P expected comparisons. At the resulting transcript T name
any direct sum N of matroids on disjoint blocks covering the labels.
Let Y be its greedy basis on the actual order, with e = E |G △ Y|.
No local answers need be computed. Use the actual conditional law

    y = E[Y | T],        g(A) = r_N(A) − y(A).

In every block independently choose the worst prefix of the block's
true order. Write S for the expected **sum** of these maxima. Then

    S = O(n L⁶/R + √(n P L/R) + L e).                             (2)

One block, no preparation and N equal to the original matroid gives
(1). The logarithms can all use any 2 ≤ R' ≤ R in place of R,
with R' in the denominators too. This allows a slower growing R'
when e/n decreases slowly. This is a quantitative complement to the
[local code result](SLICE_MASKS.md). A large gain at an intermediate
optimum by itself [need not help](PAIR_SWITCH.md). We will charge
posterior movement only for G.

## 1. How many cheap masks can the prepared problem have?

Let F_t(u) contain all subsets with g(A) ≤ u at T=t. There is a
nonnegative random allowance z_t with

    E z_T = O(n/R² + P/R + e),
    VCdim F_t(u) ≤ C (u + z_t)     for every u ≥ 0.              (3)

Here is a direct derivation. Let v_t be the largest shattered size
v ≥ n/R² for which some u ≤ c v works, or zero if absent. There
are only finitely many subset costs. For c sufficiently small the
[growing balls lemma](../channels/GROWING_BALLS.md) gives predictions on
q ≥ v_t/2 labels with at most q/64 expected errors against Y at
cost O(q log(2n/v_t)) = O(q L). Use the uniform pattern on the
shattered coordinates, completed to a set of cost ≤ u. This synthetic
law is independent of the actual conditional order, as required.
Abstain if v_t is zero. Applied at the root, the local record bound
on partial guesses gives

    0.1735 E q ≤ (P + O(L) E q)/R + 2.001 (E q/64 + e).

Thus take z_t = v_t + n/R², absorbing the cost for large R. Bounded
R is trivial throughout. This step does not assume the child prior
is itself a record.

## 2. Simultaneous sample accuracy

Prepare a grid in each block of size m. For m > ⌈R⁴⌉ sort ⌈R²⌉ random labels
sampled with replacement and use prefixes through each sampled label,
including empty and full as options. For m ≤ ⌈R⁴⌉ we could sort each
block in O(m L) comparisons and guess its entire answer. Total
expected errors on these blocks would be at most e. Applying the same partial-guess inequality as in (3) gives
expected small-block mass O(P/R + e). **Omit these blocks** from the
grid and bound their entire contribution by that mass. For large
blocks the cost is O(n L/R²). The expected sum of maximum uncovered
gap lengths is O(n L/R²), by the miss probability exp(−a⌈R²⌉/m)
for a given interval of a positions. For a union bound independent
of m, each gap starts at the beginning or just after one sampled
position. Condition on that sample and use the other draws.
Since g changes by at most one per label this bounds the discretisation
loss. Let X_j range over all unions of one grid prefix per retained
block, empty elsewhere. Every X_j is tight at Y. The index j is a
tuple of grid positions. No search over this menu costs comparisons.

Reveal, for each of the first a labels in a fresh random permutation,
its membership in **all** X_j. Binary search costs O(L) comparisons
per label. Let T_a include preparation, grid and these answers, and
write q_{a,j} = E[1_{X_j} | T_a]. Uniformly for any j selected from
T_a we have

    E ‖1_{X_j} − q_{a,j}‖² ≤ C (n/a) L (S + E z_T).             (4)

To see this, draw an independent posterior completion given T_a.
The actual and resampled versions of each X_j agree on the sample.
At fixed T=t the family F_t(u) has at most exp(C L (u+z_t)) members
by (3) and the cube code of [slack codes](SLACK_CODE.md), since
z_t ≥ n/R². Equivalently sum the binomial coefficients through
the dimension bound. Assign each set A length C' L (g(A)+z_t)
in nats. For sufficiently large C' the exponential negative lengths
sum to at most one, by grouping g(A) into intervals of width z_t
(here n/R² ≥ 1 for large R by sorting and the record bound).
A fixed pair at distance D agrees on the sample with probability
at most exp(−aD/n). Thus simultaneously for all agreeing pairs
aD/n is at most their summed lengths plus an excess of expected
positive part at most one. This union bound is before conditioning
on the revealed answers. Each completion has expected maximum
grid cost ≤ S, even when the selected index uses the sample.
Averaging the squared distance between the two completions proves
(4). It also bounds the squared movement of q for that index to
any later stage, by conditional variance.

## 3. Charge the moving maximum

It suffices to consider P < n, since otherwise revealing the entire
grid at O(n L) cost bounds its expected maximum slack by
O(√(n(P+n L)/R) + e) using the movement argument below. Start at
a₀ = min(n,⌈max(n/R,P)⌉) and double a up to n, with D = O(L)
steps. Put p_a = E[G | T_a], y_a = E[Y | T_a]. Throughout,

    E ‖p_a − p‖² = O(a L/R),       E ‖y_a − p_a‖₁ ≤ e.

The first inequality charges the entire transcript to the original
record. The same second inequality holds at T. For successive
stages a,b and an index j known at a, (4) and Cauchy–Schwarz give

    E |⟨p_b − p_a, q_{b,j} − q_{a,j}⟩| ≤ B,
    B = C L √(n(S + E z_T)/R).

The same bound applies with p_b − p in the first slot and **a new
index chosen at b** in the second. Indeed the expected maximum
squared jump of q is bounded by (4)'s right side as well. To see
this, the agreeing-pair proof bounds the expected maximum squared
distance from the actual masks to their old posterior means by
Jensen. Condition again at b and apply Jensen to the maximum.

For any index chosen at stage a and frozen thereafter,

    E [r_N(X_j) − y_a(X_j)] ≤ D B + 2e.                         (5)

Replace the rank by Y(X_j) and then Y,y_a by G,p_a at cost 2e.
The remaining covariance telescopes over future stages into the
expected inner products of the two posterior increments, since
X_j is known at the end. Bound the initial maximum
at T_{a₀} directly, using (5) plus the bound on y_{a₀}−y in
expected one-norm, O(√(n a₀ L/R) + e).

Let M_a = max_j E[g(X_j) | T_a]. At b choose a maximiser j. Write
h_a,h_b for the two conditional expected ranks at this same index,
evaluating the whole old table before selecting j. Rank feasibility
gives **h_a ≥ ⟨y_b,q_{a,j}⟩**, even though the new posterior may
be very different. Every old candidate set obeys the inequality
against every basis of N. Hence pointwise

    M_b − M_a ≤ h_b − ⟨y_b,q_{b,j}⟩
                   + ⟨y_b − y, q_{b,j} − q_{a,j}⟩.

The first term costs D B + 2e in expectation by (5). In the second
term replace y_b − y by p_b − p at cost O(e + √(nP/R)) if done
directly. To avoid repeating the preparation cost instead use
p_b − E[G | T], at cost 2e. Its squared movement is still O(b L/R)
by total variance, so the term costs B + 2e. This is the cancellation
that lets the cut change after each new batch.

At the end M_n is the realised maximum. Summing and including the
omissions gives

    S ≤ O(n L/R + √(n P L/R) + L e + L² B + P/R).

Absorb the square root in B by Young's inequality and use (3).
This proves (2). The argument gives no control of the sum over
all nested cuts on a label's path. The linear conjecture remains open.

[Lean](../../LinearMatroid/HindsightSlack.lean) checks the cross-posterior
rank cancellation in scalar form, binary covariance identity, triangular
summation and square-root absorption. The probabilistic and matroid
arguments above are written proofs.
