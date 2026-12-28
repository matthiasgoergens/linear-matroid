# What a cheap split must preserve under repeated greedy optimisation

[Calibrated random priorities](CALIBRATED.md) reproduce any given
basis marginals. A bounded potential pays for changes in the graph
of threshold partners even when every priority offset is recalculated
after observing comparisons.

[Frequent threshold partners](PIVOTAL_GRAPH.md) turn the score gap
into a cut bound and connect it to independent rounding.

Consider an ordered partition into blocks. Replace M by the direct
sum N of its slices, contracting earlier blocks and restricting to
the current block. Every N-basis is an M-basis. For a partition
into actual weight intervals the true greedy answer is unchanged.

Now forget the actual weights and assign **new independent uniform
priorities**. Compare the greedy bases on M and N with the same new
priorities. How much can the split change this completely different
optimisation problem?

* On every instance, changing k winners in expectation costs at least
  k²/(4n) in expected optimum utility. The cost telescopes through
  successive splits.
* If the universal linear-comparison conjecture fails, there is a
  sequence of [hard priors](HARD_SPLITS.md) on which every cheap
  ordered split giving o(n) expected errors must preserve these new
  winners up to o(n) expected errors too.
* The same sequence works for **any fixed number of rounds**. Each
  label can change its next priority distribution according to all
  its previous membership bits. Even a final rank test on any Boolean
  combination of the resulting bases has only o(n) expected defect.

The second conclusion for one round is closely related to the
[rank profile of a random minor](RELEASE_GAP.md). The extra difficulty
in repeating the test is that the next random set can depend on
global optimisation outcomes. Its inclusions need no longer be
independent. We handle this by optimising several bases jointly in
the potential, then recovering the sequential decisions.

## 1. Paying for changed winners

Maximise utility. Independently draw scores in [0,1] with densities
bounded by D. The distributions may differ. Let B be the best basis
of M and H **any** other M-basis, possibly chosen after observing
everything. Write k = E|B − H| and Δ for the expected score gap. Then

    k ≤ Dnδ + Δ/δ     for every δ > 0,      k² ≤ 4DnΔ.          (1)

Fix all scores except that of x. Greedy takes x above a threshold
determined by the others. For a selected noncoloop this threshold
is the best score among possible replacements in B−x. Indeed the
best basis containing x uses the greedy solution after contracting
x, independently of its score. Moving x to the end can only admit
other winners, so the best basis avoiding it keeps B−x and adds
the best replacement. Coloops never need to be charged.

Match B−H bijectively to H−B by feasible replacements at B.
For any subset S of B−H, contract B−S. The elements of H still
span the remaining rank |S|. Its nonloops there belong to H−B
and can replace some member of S by the fundamental circuit test.
Hall's condition follows. Thus each lost winner pays at least its
margin over its threshold, and the payments sum to at most the
score gap. For each label the probability of being selected within
δ above its threshold is at most Dδ. This bound requires no
independence between H and the scores. Take δ = k/(2Dn) for k > 0.

**An unconditional comparison budget.** Let U(M) be the expected
optimum total score under iid uniform scores. Define k at a split
using H optimal on N. Then Δ = U(M) − ∑ U(slice). For any recursive
tree of such partitions,

    ∑ over internal nodes v of kᵥ²/nᵥ ≤ 4U(M) ≤ 4n.

These numbers use only unweighted information. For instance U is
the integral of the expected Bernoulli-subset rank over all rates,
or can be computed by enumerating permutations and using mean order
statistics. As with [counting bases](FACE_BUDGET.md), a split into
j ≥ 2 blocks that preserves the true optimum can therefore spend
O(j−1 + k²/n) comparisons in expectation, provided the same rule
is available recursively. This k measures the actual changes to the
new optimum, not just distance to the nearest feasible basis of N.

### One repair exchange can hide arbitrarily many changes

Here is a pointwise distinction from the nearest-basis measure.
Over the binary field let e₁,…,eₘ be the unit vectors and let
sᵢ = e₁ + … + eᵢ. Use the singleton s₁ and then the ordered blocks
{eᵢ,sᵢ} for i = 2,…,m. The slices give one independent choice per
block since the preceding blocks span the earlier unit vectors.

Use decreasing score order

    eₘ, sₘ, sₘ₋₁, eₘ₋₁, sₘ₋₂, eₘ₋₂, …, s₂, e₂, s₁.

Global greedy takes the first two and all remaining unit vectors
eᵢ with i ≥ 2. At each descending step sᵢ is already spanned by
sᵢ₊₁ and eᵢ₊₁, while eᵢ adds a dimension because the span on the
first i coordinates consists only of zero and sᵢ. The final s₁
is spanned. Replacing sₘ by s₁ makes this basis feasible in the
slices. Yet local greedy takes eₘ and all sᵢ for i < m, losing
m−1 original winners. This is a fixed order, with no assertion
about how often the example occurs under random scores.

## 2. A joint test on hard priors

Use the record argument of [hard splits](HARD_SPLITS.md#choosing-a-single-hard-sequence).
Here restrict the admissible decompositions to ordered slices. The
order of the blocks need not be correct if their combined greedy
answer Y differs from the true G in o(n) expected bits. Cheap means
O(n) expected comparisons, with the partition chosen before the
independent test randomness below.

Give each label i a fresh independent copy of a random table
aᵢ(g,b₁,…,bₛ) with entries in [0,1]. The table law is common to all
labels and fixed across sizes. Evaluate

    Φ(M,G) = E_tables max_{B₁,…,Bₛ bases of M}
                ∑ᵢ aᵢ(Gᵢ, B₁ᵢ,…,Bₛᵢ).

Here subscripts denote membership bits. The optimiser sees all
tables. It need not choose the bases greedily or independently.
On the same hard sequence, for every fixed s and table law,

    E[Φ(M,G) − Φ(N,G)] = o(n).                               (2)

To see this add the statistics E_G Φ(M,G)/n to the record potential,
using the same function g(t)=3t−t² and positive summable coefficients
over rational finite laws and rational table entries. These statistics
are continuous in the prior. Evaluated with G, the sum of the slice
optima equals Φ(N,G) and cannot exceed Φ(M,G). Using Y in its place
costs at most |G △ Y|, since each changed bit affects one term by
at most one for every tuple. The conditional child priors average
back to the law of Y by the tower property. Thus each statistic's
total upward drift is at most the expected error, uniformly.
The [record inequality](HARD_SPLITS.md#paying-for-approximate-splits)
forces o(n) drift in both directions for every fixed statistic.
This proves (2). The earlier sampling and basis-count statistics
can be included simultaneously.

Rounding each table entry to a fine grid and approximating the
resulting finite law in total variation changes the expected maximum
by at most n times the mean sup-norm change per table. Thus (2)
holds for all fixed laws. Any fixed finite range of real payoffs
is allowed by shifting and scaling. This argument does not extend
to an arbitrary substitute matroid on each block, since then its
bases might not lift.

**Example.** Reward a label if at least one of s bases covers it.
The largest union of s bases must lose only o(n) in expectation.
One can also reward the exact number of times it is covered, or
make the reward depend on whether it won in the original problem.

## 3. From joint choices to adaptive rounds

At round t each label uses a fresh random score table indexed by
its own history, including its original answer bit if desired.
Tables are independent across labels and rounds. For each possible
history the selected entry has a density bounded by a fixed D on
[0,1]. Within one table entries may be dependent. Take the maximum
score basis and append its membership bits to the histories.

Run this process on M initialised by G, and on N initialised by Y,
using identical random tables. **After any fixed number of rounds,
the expected number of labels whose histories differ is o(n).**
The process is an analytical test. An algorithm can run versions
ignoring the unknown original bits for free in the comparison model.

Here are the induction details. In addition to closeness of histories
maintain (2) for arbitrary fresh terminal tables indexed by the
entire local history instead of g. Compare the two systems using
their own histories. The base case follows from (2) and the error
bound on Y.

First, the optimum score of the next round is a terminal test with
one basis. Thus the two expected scores differ by o(n). Evaluating
the N winner at the M scores costs at most one per differing history.
It is feasible in M. Conditional on the previous histories, M has
independent fresh scores, so (1) implies o(n) expected lost winners
(use fixed δ and then let δ decrease). This proves history closeness.

Second, let F(B) denote the best terminal reward in [0,n] after
appending the bits of a proposed next basis B, with terminal tables
fixed. If the true next winner is B₀, then

    F(B) − F(B₀) ≤ |B △ B₀|.

Hold every terminal choice fixed to see this. Write u for the
next-round score sum. For a fixed positive integer K the quantity

    J = max_B [K u(B) + F(B)]

is itself a permitted joint test at the *previous* history. Its
local table bundles the next scores and terminal rewards. There
is no requirement that the optimiser respect their time order.
For either system separately,

    0 ≤ E[J − K u(B₀) − F(B₀)] ≤ 4Dn/K.                       (3)

Indeed apply (1) to the maximiser in J with δ = 2/K. Twice the
expected lost winners bounds its terminal advantage. The score
penalty cancels the gap term exactly. The same reasoning applies
to the direct sum N. By induction the differences in expected J
and in expected u(B₀) are o(n) for every fixed K. Subtract in (3),
divide by n, take the limit superior, then send K to infinity.
This recovers the terminal test at the enlarged history. The order
of limits avoids assuming any rate for o(n).

For the final mask Z computed from local histories, maximise
|B ∩ Z| as terminal reward to obtain rank. Replacing the mask on
N by the one computed on M costs at most the number of mismatching
histories. Thus E[r_M(Z)−r_N(Z)] = o(n). For example take the
union of a random greedy basis and a second one that gives fresh
priority to outsiders, then intersect it with a third basis.
On actual weight intervals two nested such masks can be used as
the endpoints of the [release bound](RELEASE_GAP.md#the-two-slice-identity).

## Limits and checks

This is a necessary condition on one sequence of extremal priors.
It gives no general way yet to find a cheap split violating stability.
It allows fixed-depth local histories. Selecting the split after
seeing the random tables, assigning scores by arbitrary global
functions of previous outputs, or increasing the depth with n would
require another argument.

[Lean](../../LinearMatroid/ProbeStability.lean) checks the payment sum
given matched exchanges, the penalty cancellation, recovery of the
terminal payoff, score coupling and the quadratic energy arithmetic.
The matching existence, probability, induction over tests and
extremal-prior argument are written proofs.


[Exact checks](../../scripts/check_probe_stability.py) check (1) by summing over all priority
permutations using the mean order statistics of uniform scores on
24 binary examples and one Vámos example. They also test the
one-exchange construction for m from 2 through 40.
