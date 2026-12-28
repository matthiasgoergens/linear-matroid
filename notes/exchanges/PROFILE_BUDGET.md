# Charging a two-sided random minor to the original errors

[Stable pivot batches](STABLE_PIVOTS.md) are exactly the ideals of
a dependency order. Two projections test them without pairing up
the endpoints. A two-step update also packs local and remaining
error intervals together into the old profile.

Take an arbitrary matroid with reference basis B and a strict weight
order. Release rows S ⊆ B and outsiders T ⊆ E − B. In the local problem
contract B − S, delete the other outsiders, and start with basis S.
Write the local optimum as (S − U) ∪ W, where U ⊆ S and W ⊆ T,
and set k = |U| = |W|. All results below concern this one sample.

Here are two ways to update B. Either one suffices.

* **Restriction.** Optimise on B ∪ W. This certifies k global losers
  in B, namely the rows dropped by this solve.
* **Contraction.** Force B − U and optimise on the remaining labels.
  This certifies k global winners outside B, namely the new winners
  in this solve.

Given the local answer, either completion has rank k in the appropriate
orientation. No order on the k pairs has to be learned. With
L = (1+log* n) log₂²(2+2log* n), either costs expected
O(n + k L log₂(2L)) comparisons by [repair](../repair/REPAIR_FRONTIER.md)
and [FLOOD](../general/FLOOD.md), using the empty prediction. The sample solve
is an additional cost. One can run both completions for both sets of
certificates. We make no claim that swapping those two sets is legal.

## A budget for every interval of cuts

Draw the [rank profile](RANK_PROFILE.md) intervals from each missing
winner to its matched wrong row. For cheap prefixes P ⊆ Q, let
H(B;P,Q) count intervals starting in P and ending outside Q. In
particular H(B;P,P) is the usual prefix deficit. Use the same cuts
on the local problem by intersecting with its ground set.

**Theorem.** Write C for either completed basis. Simultaneously for
every P ⊆ Q,

    H(C;P,Q) + H(local;P,Q) ≤ H(B;P,Q).                         (1)

This also holds with any restriction pool D ⊇ B ∪ W. If D contains
B but misses e members of W, add e to the right side.

Thus one can charge all the local solves in a sequence of updates
to the initial profile, separately at each rectangle of the rank
table. The samples and the choice of completion can be adaptive.
If we score each interval by the square of its length in order
positions, the same additive inequality holds for total scores.
Indeed that square counts ordered pairs of cuts crossed, so sum
(1) over diagonal cuts once and over strict pairs twice. Use the
original order positions even in the sample. Any nonnegative linear
combination of rectangle counts works.

### Proof

Every x in W wins on B ∪ T since undoing contractions only weakens
its greedy test. Hence it wins on B ∪ W. The k displaced rows
are global losers since a greedy rejection persists on enlarging
the ground. Duality with reversed order gives the other certificates.

Write r for rank, A = B ∩ Q, R = A ∪ (B − S), and J = D ∩ Q.
Write Δ(Z,X) = r(Z ∪ X) − r(Z). The rectangle formula gives

    H(B;P,Q)     = Δ(A,P),
    H(local;P,Q) = Δ(R,T ∩ P),
    H(C;P,Q)     = Δ(J,P).

The last equality holds because the greedy basis on D through Q
spans J and is contained in J. For the local equality all local
rows in P are already in R.

Put V = W ∩ D ∩ P. The local greedy scan through P spans T ∩ P
using the contractions, rows through P and W through P. Thus

    Δ(R,T ∩ P) ≤ Δ(R,V) + e ≤ Δ(A,V) + e.

Since A ∪ V ⊆ J and V ⊆ P, diminishing returns gives

    Δ(J,P) ≤ Δ(A ∪ V,P) = Δ(A,P) − Δ(A,V).

Add the inequalities. In the reversed dual swap P,Q for E − Q,E − P.
Its rectangle counts are the same, with endpoints reversed, so the
proof gives (1) for the contraction update too.

## Independent thinning inside the sample

Suppose rows and outsiders are sampled independently at rates a
and t respectively. There is a coupling under which **one independent
rate-(a·t) thinning of the old intervals** injects into containing local
intervals. Here the rate is the product a times t. Consequently the
same coupling gives, at *all* rectangles,

    H(C;P,Q) ≤ number of unmarked old intervals crossing both cuts.

For each fixed rectangle the upper bound is binomial with parameters
H(B;P,Q) and 1−at. The coupling does not require a separate union
bound over rectangles. It does not assert an independent distribution
for the new profile. It strengthens the [sampled error count](../sampling/SHARED_SAMPLE.md)
by tracking the positions of errors.

First contract B − S without deleting outsiders. Every sampled wrong
row b still loses, and its interval now starts at or before the old
start. Indeed the [partner test](PROFILE_THINNING.md#why-an-endpoint-can-only-move-inwards)
checks when b is spanned by the current prefix and the cheaper
rows. The new test includes all those labels, either explicitly or
by contraction. The resulting left endpoints are distinct outsiders.
Now reveal the outsider coins. Deleting unsampled outsiders is
exactly the same contraction operation in the reversed dual, so each
retained left endpoint keeps an interval with weakly later right
endpoint. Conditional on the row coins, these second tests are
independent rate-t coins because their target labels are distinct.
This gives the claimed product thinning, even though the actual
target of the second coin may depend on all first coins.

In fact the local intervals themselves inject into containing old
intervals. For contraction of reference rows, any local winning
outsider x wins globally. Its local partner is no dearer than its
old partner. In the profile, x must raise rank over cheaper outsiders
and rows remaining after releasing a dear-first prefix of rows.
At any given cut the local test includes *extra* contracted rows,
so success implies success in the old test. The first success as
we release from the dear end can only come later. Apply this in
both orientations to compose the injections. The upper and lower
injections need not use the same original intervals.

## Why completing the sample matters

Use four binary columns in increasing order x, y, b, c, represented
by (1,0), (0,1), (1,0), (1,1). Start at B = {b,c}, release b and y.
The original intervals are [x,b] and [y,c]. The sample has [y,b].
Just lifting the answer gives {y,c} with interval **[x,c]**. Thus
the rectangle P = {x}, Q = {x,y,b} has increased from zero to one.
This is possible even though every ordinary prefix deficit weakly
decreases. At P = Q direct lifting always satisfies equality in
(1) by subtracting the two prefix counts.

The restriction completion gives {y,b}, and the contraction
completion gives {x,c}. Both avoid the long interval. This also
illustrates why counting only the number of errors can miss what a
two-sided release did.

## Scope and checks

For constant a,t the sample consumes a constant fraction in
expectation at each rectangle, but the sample itself can still be
a linear-sized arbitrary optimisation problem, and k can be linear.
The theorem does not pay those costs. Choosing very small rates
reduces the cost and also reduces the guaranteed progress.

[ProfileBudget.lean](../../LinearMatroid/ProfileBudget.lean) proves the
rank budget with missing winners and the span implication used to
stretch intervals. Interpretation via the profile, factorisation of
the random choices and comparison costs are written arguments.
[The checks](../../scripts/check_profile_budget.py) used 3,000 random binary and
Vámos examples plus the four-column example, testing 89,600 cut
pairs, both completions, incomplete pools, and the two-step marking.
The direct lift violated (1) on 67 cut pairs.
