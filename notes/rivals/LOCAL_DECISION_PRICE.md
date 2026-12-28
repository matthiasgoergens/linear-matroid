# One price vector for all local experiments

The [decision price](../entropy/DECISION_PRICE.md) is a root statement.
Here we allow arbitrary overlapping local problems, chosen after
an experiment. Their solutions need only be useful for *some*
labels. No entropy-deficit hypothesis is needed.

Take a record instance of size n, with comparison rate R > 0,
as in [hard splits](HARD_SPLITS.md). Make an initial experiment
with countably valued transcript T and expected cost C. Fix 0 < t ≤ 1/2.

**Theorem.** There are nonnegative prices bᵢ(T), with

    E Σᵢ bᵢ ≤ 3(C/R + K n/R + 24tn),                          (1)

for an absolute constant K. Given T, choose **any** set A of
labels and any experiment comparing arbitrary original labels. It may
report any subset of A with guesses for their global membership.
Let f, e and c be its conditional expected number of reports,
number of wrong reports and comparison cost. Simultaneously,

    (3/4) f ≤ c/R + 48 e/t + Σ_{i∈A} bᵢ(T).                 (2)

The experiment need not know its error count. Quantification is
over decision trees on the original ground set, with public information T. A tree may
use the entire original matroid and prior. The prices are analysis
data. They need not be recovered by a comparison algorithm.

For C = o(nR) on a hard sequence we may take t tending slowly to
zero. The expected total price is then o(n). In particular, in
every set where the average price is small, an accurate algorithm
reporting a positive fraction must spend order R comparisons per
report. The same prices work across unrelated subproblems of very
different sizes.

## First allow mistakes in global decisions

Suppose a procedure on the original instance reports F labels
with k mistakes in expectation, for expected cost Q. Both F and k
denote means. We claim

    F ≤ (Q + K n)/R + 24tn + 48 k/t.                          (3)

Contract guessed winners, delete guessed losers and optimise the
residual minor at its conditional distributional cost. Its true
answer on the free labels differs from the original there by
at most the number of incorrect guesses. Indeed using the true
fixed bits gives exactly the original free answer, and each
change of contraction changes at most one free bit by
[context transfer](CONTEXT_TRANSFER.md). The lifted prediction
therefore has at most 2k expected wrong bits.

Write W' for the conditional residual potential. Just as in the
[exact price proof](../entropy/DECISION_PRICE.md#exact-decisions-pay-their-own-way),
apply the perspective tangent to each normalised statistic.
Relative to using the true free bits, the extra rank mass is
at most k. The marginal variance mass and the weighted sum of
truncated marginal masses each change by at most k, since their
scalar functions are 1-Lipschitz and the truncation coefficients
sum to one. For entropy, encode the free error vector padded
with zeros on fixed labels using independent Bernoulli(t) bits.
Its mean conditional entropy is at most

    e₀ = k log₂(1/t) + 2tn,

since −log₂(1−t) ≤ 2t. Conditioning and restriction of the true
bits cannot raise their expected total entropy. The tangent
slopes are at most three, giving

    E W' ≤ W − F + 9k + 3e₀.

Use one [square repair](../repair/SQUARE_REPAIR.md) at rate t. Its expected
child size in total is at most 2tn + 4k/t. Use the ceiling mixture
at cost at most 9R per child label and K n comparisons for filters.
The composite always correct algorithm must cost at least RW.
Cancel RW and use 9 + 3 log₂(1/t) ≤ 12/t to obtain (3).
As in the record argument the residual solver can use an arbitrary
exact tree on histories outside the prior support.

## A fractional packing and its dual

In fact we can charge **only the reports actually made**. Write
π for the order, μ for its conditional law given T, and Dⱼ(π) for
the labels reported by deterministic experiment j. There exist
prices 0 ≤ pᵢ(T,π) ≤ 3/4 with bᵢ(T) = E[pᵢ(T,π) | T] satisfying
(1) and

    (3/4) fⱼ ≤ cⱼ/R + 48 eⱼ/t + E[Σ_{i∈Dⱼ(π)} pᵢ(T,π) | T].

This implies (2) by nonnegativity. In particular two experiments
can read all the same inputs and even have identical sets of
potential outputs. They do not compete for any price if they never
report the same label on the same order.

For fixed T prune repeated questions, leaving finitely many
deterministic experiments. Assign arbitrary weights λⱼ ≥ 0.
For each supported pair (i,π) write

    Lᵢ(π) = Σ_{j : i∈Dⱼ(π)} λⱼ,      yᵢ(π) = min(1,Lᵢ(π)).

Choose weights using T alone. Run independent trials for each
experiment j with expected number of executions λⱼ/3. For example,
take an integer M ≥ max(1,λⱼ) and use M trials of probability
λⱼ/(3M). Keep the first report of each label in a fixed trial
order. A mistaken retained report requires a mistaken trial report.

Given T and π the chance q of missing label i satisfies q(1+s) ≤ 1
where s = Lᵢ(π)/3. Indeed a trial of probability p reporting i on
success multiplies q by 1−p and increases s by p. The invariant
follows from (1−p)(1+s+p) ≤ 1+s. Thus 4(1−q) ≥ min(1,3s):
if q > 3/4 use 1−q ≥ qs. Averaging gives

    F ≥ (1/4) E Σᵢ yᵢ(π),
    k ≤ E Σⱼ (λⱼ/3) eⱼ,       Q ≤ C + E Σⱼ (λⱼ/3) cⱼ.

Multiply (3) by three. The expected maximum, optimising separately
for each T, of

    (3/4) Σ_{i,π} μ(π) yᵢ(π) − Σⱼ λⱼ (cⱼ/R + 48eⱼ/t)

is bounded by the right side of (1). This is a finite linear
program with nonnegative variables λ,y and constraints y ≤ L
and y ≤ 1. Its dual assigns masses aᵢ(π), zᵢ(π) ≥ 0 to those
constraints respectively, minimising Σ z subject to

    aᵢ(π) + zᵢ(π) ≥ (3/4) μ(π),
    Σ_{π} Σ_{i∈Dⱼ(π)} aᵢ(π) ≤ cⱼ/R + 48eⱼ/t.

We can decrease masses until the first inequalities are equalities.
Set pᵢ(T,π) = zᵢ(π)/μ(π). This proves the claim by LP duality.
Averaging permits randomised experiments. No independence between
answers was used.

Equivalently, **erase a small set of order-label pairs once for
all experiments**. Erase those with pᵢ > 3/8. Their expected count
per order is at most (8/3) times (1)'s right side. On the remaining
pairs every experiment has conditional expected report count at
most (8/3)(c/R + 48e/t), since even on erased pairs 3/4 − pᵢ is
nonnegative. The erasure is for analysis and need not be detectable.
For exact certificates this says every surviving report costs
at least 3R/8 comparisons on average, with no additive overhead.

One consequence is a direct sum bound for a collection of routines
whose outputs are disjoint on each order. The routines may decide
which labels to handle *after* their comparisons. Their expected
total price charge is at most (1) even when the union of potential
outputs of each routine is the entire ground set. For a single
such collection one could simply run them all and use (3). The
dual gives the same prices for all possible collections at once.

## Application to closed blocks at every scale

Given T take any m-label matroid N on A and let k_A be the expected
Hamming error of its minimum basis against G restricted to A,
conditional on T. Put b(A) = Σ_{i∈A} bᵢ. Any certificates for N
give global guesses with at most k_A expected mistakes.

Spend c₀ expected local comparisons, choose a basis of N, a polarity
and h₀ suspended outsiders, then run the nomination algorithm of
[the root proof](../entropy/DECISION_PRICE.md#cheap-rows-at-any-chosen-basis).
Let g_d count rows with at most d cheaper unsuspended partners.
Use the round maximising w − 53h, skipping a negative score. The
same sample at rate 1/18 produces at least w−17h expected reports
at sample price at most R(w+h)/2. Hence

    (3/4)(w−17h) − (w+h)/2 = (w−53h)/4.

The growth bound is now g_d ≤ 54^d (53h₀ + max(0,max(w−53h))).
Apply (2) to obtain

    E[g_d | T] ≤ 54^d (53 E[h₀ | T] +
        4(b(A) + 48 k_A/t + (c₀ + K' (d+1)m)/R)).             (4)

Take the full price search from [dense seal](../general/DENSE_SEAL.md) on N
at cost O(d 2048^d m). Choose by free search the candidate basis
and at most m/(8192 d 2048^d) exceptional vertices maximising the
count of vertices of degree below d outside the exceptions, ignoring
certified forward edges. Orient towards the larger side of that
count and suspend exceptional outsiders. At the actual optimum the
search certifies every crossing outside the exceptions. Thus if u
counts low internal degrees in the hidden closed blocks, (4) gives

    E[u | T] ≤ O(m (54/2048)^d / d +
        54^d (b(A) + k_A/t + d 2048^d m/R)).                  (5)

The price search need never actually run. The hidden closing plan
is defined by N and its real order before that search. The bound
therefore holds for every choice of N simultaneously, with the
same b. This is stronger than applying the root result to minors
assumed to have nearly maximal cost.

## A maximum along each path

Suppose T describes a laminar family of nonempty sets A with
one proposed N per set. This applies also to the example below.
If a recursive algorithm uses parent answers to choose child
minors, T must include enough paid information to specify those
minors. For every T-chosen disjoint subfamily
suppose E Σ k_A ≤ κ n, with κ = o(1). For example, if a recursive
prediction starts at the original optimum and expected total bit
changes on descent are at most κ n, sum triangle inequalities on
paths to the selected sets. No one change is counted twice because
the selected sets are disjoint. This condition does not bound the
sum over all depths by κ n.

Take C = o(nR) and t tending to zero with κ/t tending to zero.
Along a uniformly random label's path the maximum of

    (b(A) + k_A/t) / |A|

tends to zero in probability. Indeed for any threshold η > 0 take
the inclusion-maximal sets exceeding it. These are disjoint, and
their expected total size divided by n is at most

    (E Σ bᵢ / n + κ/t) / η.

In (5) first take d fixed and then let it grow sufficiently slowly.
The largest **conditional expected fraction** of low-degree closed
vertices along a uniform path tends to zero in probability, hence
also in mean, without a factor for the depth. This concerns a
maximum of conditional means, not the realised maximum. At growing
node sizes the [short code](../entropy/DECISION_PRICE.md#the-hidden-forest-code-gets-cheaper)
therefore has small expected bits per label at these nodes.

This last conclusion does not yet bound the *sum* of code lengths
through an unbounded number of levels. Nor does the argument assume
we can already construct a cheap, accurate tree down to singleton
leaves. Such a tree would itself violate (2) on the singleton tasks.

[DecisionPrice.lean](../../LinearMatroid/DecisionPrice.lean) verifies
the noisy price arithmetic, independent trial bound, overlap payment, round growth and
propagation of errors. The conditional probability estimates,
packing duality, and recursive application are written proofs.
