# How much do we need to learn per comparison?

[Two witnesses for a lost winner](../general/WITNESS_TRANSFER.md) transfer errors from approximate helpers and give a joint detection test for linear comparisons.

[A stronger variance cutoff](GROUP_ROWS.md#the-posterior-on-a-hard-block) allows 0.1155 n in place of n/192 and a lower bound of 0.087 on every minority probability.

[A two-sided test](DECISION_TEST.md) gives local inequalities for a counterexample and a way to rule one out using cheap exits.

[Noisy majorities](../sampling/NOISY_CORE.md) allow mistakes in a recursive
auxiliary problem. For restrictions the best expected score is
a distance to a transformed basis polytope at balanced rank.

**Update.** [Affine orders](AFFINE_ORDER.md) rule out all bounded-depth
experiments as a universal way of establishing the conjecture.
For [independent but nonidentical weights](PRODUCT_PIVOTS.md) even
one comparison suffices for the local gain inequality.

[Prediction and repair](../repair/PREDICT.md) suffice for exact optimisation.
Here we reduce the required prediction to **any positive constant
rate of learning**, allowing the algorithm to choose the scale. This
also gives a test using only a single local weight threshold.

## An equivalent conjecture

Fix any known matroid and any distribution on strict orders, including
correlated orders and distributions supported on very few permutations.
Write G for the optimum, pₓ = Pr[x ∈ G], and

    V = ∑ pₓ(1−pₓ).

An experiment is a finite deterministic comparison tree. It may use the
distribution in deciding what to compare. At its leaf write qₓ for the
conditional probability of membership. Let C denote its expected cost.

**Conjecture.** There exists an absolute a > 0 such that whenever
V > n/192, some experiment of positive expected cost has

    E ∑ (qₓ−pₓ)² ≥ a C.                                      (1)

There is no minimum number of labels to settle. One comparison changing
one marginal substantially would do. Occasionally an expensive adaptive
experiment might be the right choice. All unweighted work, including
inferring the probabilities, is free.

**Theorem.** (1) is equivalent to the general Las Vegas linear
comparison conjecture.

Necessity follows by solving exactly. The gain is V and the expected
cost is O(n). Fix the randomness to get a deterministic tree of at most
the average cost under this distribution, correct on its support.
There are finitely many inputs, so almost surely every supported input
terminates correctly. Prune impossible branches.

For sufficiency start with any prior. At each reached leaf with
conditional V > n/192, use (1) on its conditional distribution.
For a Bernoulli variable the variance drop in expectation is the
expected squared change of its conditional mean. Thus the drop in V
pays for each experiment. Prune comparisons with certain answers.
The first remaining comparison strictly reduces the finite support
on either branch, so the process stops. Its expected cost is at most
n/(4a), since V starts at most n/4. At a stopping leaf predict the
r largest marginals, with r the rank. This misses at most V winners
in conditional expectation. Indeed an independent draw from the
posterior basis distribution misses V on average, and taking the
largest marginals maximises expected overlap among all r-sets.

It matters here that a single randomised predictor must work for
**every fixed weight order**. Apply finite minimax to loss

    missed winners + (a/48) × comparisons.

For every distribution we just constructed a tree with expected loss
at most n/192 + n/192 = n/96. Give unreachable leaves arbitrary r-sets
and forbid repeated queries on a path. The game then has finitely many
trees. Minimax gives a mixture with expected loss at most n/96 on each
order. Consequently expected misses are at most n/96 and expected
comparisons at most n/(2a) simultaneously. One can shrink a to a
positive rational and solve the finite game by exhaustive unweighted
computation. This last construction requires no input prior.
[Prediction and repair](../repair/PREDICT.md) now gives the exact algorithm.

## How to witness progress without computing the posterior

An experiment may return an arbitrary real vector v. The expected score

    E [2 ∑ vₓ (1[x ∈ G] − pₓ) − ∑ vₓ²]

is at most the left side of (1), by conditioning on the leaf and
completing the square. A positive constant score per comparison
suffices. This permits either polarity and arbitrary abstentions.
In particular one can choose a random set W at the leaf and score
v = ε on W and zero elsewhere. It suffices that

    E [ |G ∩ W| − p(W) ] ≥ ε m,    |W| ≤ m,    C = O(m),

where p(S) denotes the sum of the initial marginals on S. This
requires only a constant advantage over those marginals. Even a set
containing mostly losers may work. Here and below any fixed positive
ε suffices, at any scale m ≥ 1.

## Looking only at the actual threshold

Define the slack f(S) = r(S) − p(S). This is nonnegative, submodular,
and zero on the empty and full sets. Choose **any** fixed C₀ ⊂ D,
put A = D − C₀, m = |A|, and expose the cheapest k labels W of A
by linear selection for a fixed k. Put R = C₀ ∪ W.

**Local test.** The following is a lower bound on the expected
advantage of W over its marginals.

    E [ |G ∩ W| − p(W) ] ≥ E f(R) − f(C₀) − f(D).              (2)

To prove it write h(S) = r(S) − |G ∩ S| for this particular order.
It too is submodular and nonnegative. Take a global cheap prefix L
whose intersection with A is W. Then h(L) = 0 by greedy and

    h(R) = h(C₀ ∪ (D ∩ L)) ≤ h(C₀) + h(D ∩ L) ≤ h(C₀) + h(D).

The left side of (2) equals E[f(R)−h(R)] because C₀ is fixed.
Taking expectations proves (2). Neither L nor the order within W is
needed. This argument uses a single actual threshold in place of the
[simultaneous projection requirements](../projections/UNION_BARRIER.md).

In particular, an entirely unweighted search can look for two sets
C₀ ⊂ D whose intervening sets of some fixed cardinality all have slack
at least f(C₀)+f(D)+εm. The experiment is then known to work regardless
of how the local order is distributed given these marginals.

For example on disjoint parallel pairs with independent fair orientations,
a global median can have zero slack if it ends between pairs. Taking
D to be one pair and C₀ empty gives slack 1/2 for the first label and
zero at both ends. More generally choose two nested tight sets with
a two-label difference of rank one. If both labels have marginal at
least ε, the first one has slack at least ε in that interval. Indeed
both raise rank over the smaller tight set because each sometimes wins
and that set is spanned by its winners almost surely.

## A necessary condition on a hard distribution

If the general linear bound fails, there must be a sequence of
matroids and distributions with V > n/192 where the supremum of
gain per comparison tends to zero. For these distributions **uniformly**
over all intervals and k,

    E f(C₀ ∪ W) ≤ f(C₀) + f(D) + o(|D − C₀|).

Otherwise (2) and the score test give a positive rate. In particular
every global prefix has expected slack o(n). This condition also
applies inside arbitrarily small intervals, including those found by
exponential search using the distribution. Any experiment revealing
many memberships with marginals bounded away from zero and one also
violates the small-rate condition, since each such revelation contributes
a constant to squared movement.

The unresolved step is proving a positive rate by these tests or by
other experiments. A failure of the local threshold test alone would
leave (1) open.

## Formal scope

[Posterior.lean](../../LinearMatroid/Posterior.lean) checks rational variance
and score identities, accounting over finite trees of experiments,
rank submodularity and the submodular inequality for the local test.
The probability interpretation, finite minimax step and invocation of
the prediction algorithm are written arguments.

## A limit of the slack lower bound

Even searching every interval and local threshold, the **right side**
of (2) divided by m need not reach a positive constant. In the example
below a single comparison still meets (1). Thus a counterexample to
the rank estimate does not refute the conjecture.

On n = 2b labels in b pairs, allow independent sets of size at most b
containing at most k complete pairs, with 1 ≤ k ≤ b/2. These rules
give a matroid. For augmentation, if the smaller set already has k
complete pairs it meets fewer pairs than the larger set, so take a
label from a fresh pair. Otherwise any new label works. Picking one
per pair gives a partition into two bases by taking the complement
as well.

Order the pairs uniformly at random, each pair consecutive with a
fair independent orientation. Greedy takes both labels in the first
k pairs, the cheaper in the next b−2k pairs and neither in the last k.
Every marginal is 1/2 by symmetry. Comparing one fixed pair moves both
its marginals by 1/2−k/b in absolute value. Its gain is therefore at
least 2(1/2−k/b)².

Write s(S) for the number of pairs split by S. The rank is the minimum
of |S|, b, and the number of pairs met plus k, by taking one per pair
before adding duplicates. Thus

    2 f(S) = min(|S|, n−|S|, 2k+s(S)).

Consider any interval C₀ ⊂ D and any R exposed as in (2). We have

    s(R) ≤ s(C₀) + s(D) + 1.

Indeed a newly split pair with neither endpoint set splitting it
has both labels in D − C₀. At most one such pair straddles the local
threshold. Also 2f is 1-Lipschitz per label by the rank formula.

Suppose the doubled excess 2(f(R)−f(C₀)−f(D)) is positive. Neither
the complement term for C₀ nor the size term for D can minimise,
by nesting. If either endpoint uses the split-pair term, that endpoint
has doubled slack at least 2k, so Lipschitz continuity from the other
endpoint forces m > 2k. The doubled excess is at most one, by the
split bound, s(C₀) ≤ |C₀| and s(D) ≤ n−|D|. Otherwise the two endpoint
values sum to n−m, so positivity requires m > n/2 and the doubled
excess is at most 2k+1 by the same split bound.

Consequently the positive excess per local label is O(1/k + k/n),
even pointwise. Take k of order √n. The issue is that (2) charges
the entire endpoint slack, even when the two labels being compared
are rarely affected by that slack. The left side for a single pair
with k much smaller than b is close to 1/2.

[SlackPairs.lean](../../LinearMatroid/SlackPairs.lean) verifies the per-pair
split inequality and the numerical barrier from the rank formula and
split counts. The matroid construction and distribution are written
arguments.

[Single-comparison tests](PIVOT_GAIN.md) relate expected predecessor
slack to the best comparison at a pivot, including a bound computable
just from membership marginals and pairwise order probabilities.

[Learning with a short list](RARE_SCALE.md) gives a sufficient condition
on the mass of likely bases and separates squared movement from the
information rate about the entire answer.
