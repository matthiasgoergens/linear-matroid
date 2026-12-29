# Free adaptive selection and hardness under the actual posterior

[Deleting the omissions](PREFIX_ORACLE.md) extends the worst-rate reduction to a tower of adaptive monotone prefix queries and gives a converse using independent copies.

Suppose we can ask for the median of any subset and get back the
pivot **and the partition of the entire ground set around it**.
We can even choose the next subset using earlier answers. How much
can this help with matroid optimisation?

## A finite comparison between models

Use strict orders and charge only weight comparisons. Write A(N) for
the largest optimal worst-input expected comparison rate per label
for exact minimum basis through size N. Write B(N,k) for the same
quantity with the following free information, for an integer k ≥ 1.

* Initially give the sets in k consecutive weight buckets of as
  equal sizes as possible, using publicly fixed cut positions.
* Allow k adaptive queries. Each specifies any nonempty subset and
  any valid order statistic within it. Return the selected label
  and the sets of all cheaper and all dearer labels in the input.

Then

    B(N,k) ≤ A(N) ≤ O(1 + B(N,k) + √log₂(2k)).                  (1)

Even an expected query budget on each input suffices. The bound
is uniform in N and k. In particular if A diverges, granting
2^o(A(N)²) queries preserves the order of growth of the worst rate.
This is a reduction for the worst matroid **through a size ceiling**.
It gives no such guarantee on a particular matroid like a uniform
one, where one query can give the entire answer.

### Simulate the extra information on a hard prior

Take the [local record](../prediction/LOCAL_RECORD.md) through N,
size n, price 1/R with R comparable to A(N). Its optimal expected
cost in wrong membership bits plus comparisons/R is

    d n + η Σ pᵢ(1−pᵢ),    d = 0.1735,    η = 0.001,

where pᵢ are its membership probabilities. If R is bounded or
log₂(2k) ≥ R² the upper bound in (1) already holds. Otherwise for
sufficiently large R we have

    k log₂(2k) = O(n),
    max(1, A(ceil(log₂(2k+1)))) ≤ R/40.

Indeed dR ≤ A(n) by exact solution. The [general upper bound](../general/FUTURE_TREES.md)
at size 2^(2R²) is o(R), so n exceeds even that size.

Take k independent uniform sample labels with replacement and sort
the distinct labels. [Direct gap search](DIRECT_GAPS.md) gives all
but O(n/R) expected addresses among the singleton pivots and gaps
in O(n) expected comparisons. Binary search the identified omissions.
The total expected cost so far is

    O(n (1 + log₂(2k)/R)).                                      (2)

Regularise the grid to the prescribed k buckets. For each prescribed
cut inside a gap use linear selection on that gap, reusing its original
label set even if several cuts hit it. At any fixed cut the expected
straddling gap size is at most 2n/(k+1). Conditional on the order,
the probability of missing the first j labels on either side is
(1−j/n)^k when they exist. Sum over j and use the integral bound.
The extra expected cost is O(n). The exact sets now suffice to
answer **any** subset selection query by counting how many members
lie in each bucket, selecting in just one bucket and partitioning
that entire bucket around the pivot. This costs O(ceil(n/k)) per
query even for queries depending on every earlier comparison.

Run an optimal augmented solver with fresh coins, showing it just
the promised information. The simulation costs (2) in addition to
its ordinary comparisons. This works averaged on the record, which
is all the lower bound needs. Hence

    dR ≤ B(N,k) + O(1 + log₂(2k)/R).

Multiply by R. At least one term on the right pays half, giving (1).
In fact the same proof works if B measures the ordinary comparison
rate of predictors making at most (d−γ)n expected bit errors on
each input, with the upper bound constant depending on fixed γ > 0.
Only the upper bound on A is claimed for that variant.

## Which distribution is hard inside an interval?

[Grid deficit](GRID_DEFICIT.md) gives hardness on long intervals
chosen even in hindsight, for some law on each minor. Here we use
the **actual conditional law**. We must specify when the choice is
made. Throughout assume R large and log₂(2k) ≤ R². Put

    b = ceil(n/k),     ρ = 1/R + log₂(2k)/R².

Let T be any initial experiment using O(n) expected comparisons.
For a positional interval I, after T tell a predictor the sets of
labels before I and in I. Contract the former and restrict to the
latter. Its optimum is exactly the global answer G on I, by the
greedy rank test. Permit comparisons of any original labels and
even floor(k |I|/n) free adaptive selection queries as above.
Let V_I(T) be the minimum conditional expected errors on I plus
comparisons/R, **averaging over the still unknown endpoint sets**.
The predictor can choose a different strategy for every revelation.

For an independent uniform position x,

    Pr[there exists I containing x with |I| ≥ b and
                  V_I(T) ≤ (d−ε)|I|] = O(ρ/ε)                  (3)

for every ε > 0. Thus at k exponential in R the exceptional
probability is O(1/(Rε)). Even with log₂ k = o(R²) it vanishes
for fixed ε. No independence between regions is needed.

### A budget that can follow a random interval

For any set of positions I define the random reference loss

    L(I) = d |I| + η Σ_{labels i in I} (Gᵢ − pᵢ)².

It adds pointwise, and E L(all) is the record value. Whenever the
endpoint sets are known, conditional expected L(I) pays for a
predictor on the slice. Indeed if q is a current membership
probability then the conditional squared loss is

    q(1−q) + (q−pᵢ)².

The defining ceiling of the record pays for prediction with just
the variance term. This works even for an interval chosen using
the observed information. Thus Q_I(T) = E[L(I) | T] − V_I(T)
is nonnegative.

Choose a disjoint family of intervals of length at least b maximising
the sum of Q after T. There are at most k. Reveal their endpoints
with at most 2k global selections, then run their predictors, using
at most k further selections. Use the grid simulator above, hiding
all information except what each predictor was promised. We can
construct the grid with independent sampling coins and ignore T
during construction, so (2) holds unconditionally. A constant
multiple of k queries still costs O(n) after construction.
Fill the intervening gaps with ordinary slice predictors given the
full available transcript. Their expected cost is covered by the
remaining reference loss. By optimality of the record,

    E max_disjoint Σ Q_I(T) ≤ O(nρ).                           (4)

Indeed any saving beyond the priced simulation and T would beat
the record on the whole input. The same argument works with any
T-dependent disjoint family meeting the query budget.

Every bad interval in (3) has Q at least ε times its length.
Repeatedly keep a longest bad interval and discard those meeting
it. The discarded intervals fit in the kept one extended by its
length on each side. Thus the bad positions number at most three
times the kept volume. Apply (4).

## After seeing the endpoints, at many times

There is also a version with no averaging over the revealed sets.
Start with the whole range and adaptively split current intervals
at rank cuts, using at most k splits. Permit O(n) expected ordinary
comparisons and O(k) further selection queries during exploration.
At each stage use the **entire public history so far**. For each
current cell I let V be its conditional prediction value with the
same local query allowance, now that its endpoint sets are known.
An independent uniform position has probability O(ρ/ε) of **ever**
lying in a current cell with V ≤ (d−ε)|I|. This includes every
level of a dyadic subdivision with k leaves.

Mark each first bad cell along a path, ignoring its descendants.
Run the exploration unchanged, saving each marked history. The
marks are disjoint. Run the corresponding predictors using only
their saved information and their own new answers. Selection for
a mark was decided at that history, so later observations do not
bias the average bill when ignored. Complete unmarked final cells
using their reference budgets. As in (4) the expected saving on
the marks is at most O(nρ). This proves the claim without a union
bound over observation times.

The last guarantee concerns one adaptive exploration policy at a
time. It does not give the posterior after an omniscient helper
chooses an interval using the hidden order. Nor can we simply set
k = n in the simulator. Completing the omitted addresses then costs
too much. A route to linearity would be to beat the record's error
budget at ordinary cost o(nR) with log₂ k = o(R²) free selections.

[Lean](../../LinearMatroid/ConditionalIntervals.lean) checks the
reference inequality, query volume, packing accounting, an additive
stopping induction and the final quadratic alternative. The oracle
simulation, conditional probability and comparison-tree reductions
are written proofs.
