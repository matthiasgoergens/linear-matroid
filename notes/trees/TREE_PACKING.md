# Hide disagreements from every public tree at once

[Choosing rivals after sampling](TREE_REPLAY.md) gives a constant
number of adaptive tester runs for certain random tree distributions.
The matching can change with the sample. The general case remains open.

[Recursive rival discovery](../rivals/RIVAL_RECURSION.md) allows fresh
linear-cost tester runs on ordinary inputs if repeated priorities
save a logarithmic factor raised to any fixed power greater than one.
Geometrically shrinking comparison batches suffice for the cost bound.

[Sampling adaptive trees](ADAPTIVE_TREES.md) lets a tester spend
comparisons to discover rivals. A predictor uses O(log(2 + log* n))
tester runs and O(n) further expected comparisons at fixed accuracy
and width. Finding a universally effective tester remains open.

[Routing through gap prices](TREE_SLOTS.md) characterises exactly
which comparisons a tree can cover. Testing its cuts independently
can lose a logarithmic factor even on a matching.

[Shared representatives](SHARED_REPS.md) yield a test for **arbitrary**
matroids, with no assumption about a public family covering all bases.
The test asks what any proposed hard distribution must look like
after a modest number of comparisons.

## What one tree can see

Fix a prior on strict orders P and a rule matching disagreements of
two greedy bases by inversions J(P,Q). For example choose a
[feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
at the first optimum. It can depend on both orders. Fix k ≥ 1.

A test is a binary tree T on **any nonempty subset** of the labels.
Give the scorer both orders. On T it can draw any graph of inequalities
true under P with directional triangular lengths at most k. Its score
s(T,P,Q) is the maximum number of pairs of J appearing as arcs of
that graph. It can include as many extra true inequalities as it likes
subject to the width bound. It need not exhibit a matroid.

For instance a test can count any submatching routing at most k
pairs each way across each cut. It can also count arbitrarily many
pairs straddling a common gap on its labels, by completing them to
a rectangle. Both the routes and the gap can be chosen in hindsight.

**Theorem.** For any 0 < ε < 1 there is a comparison learner of
expected cost O(n log₂(2+k/ε)). Draw Q independently from the posterior
given its transcript, including its coins. Then simultaneously for
all public trees

    E s(T,P,Q) ≤ ε |T|.

The learner can depend on the prior and matching rule. The tester can
see the resulting coupling before choosing T. Only the scorer can
see the realised orders. In particular the test cannot pick the
two endpoints of an actual inversion after seeing it.

## Why tiny trees do not spoil the bound

Fix a distribution a on tests. Give tree T weight

    w(T) = K n a(T) / |T|,        K = ⌈1/ε⌉.

Run shared representatives at δ=1/2. For every outcome choose the
maximising graphs separately on each tree. Write c(x) for total
charged weight at x, so Σ c(x) ≤ W with E W ≤ n/8.

For every reversal x → y of the common matching, let l(x,y) be the
total weight of the chosen graphs containing it. Even if this is
much larger than one,

    l(x,y) ≤ 1/2 + c(x) + c(y).

Indeed just before the first half-unit co-block threshold, less than
half a unit could already be internal. Every other covering occurrence
must have charged x or y. Otherwise the shared keys certify x < y
at the threshold test, incompatible with the posterior order Q.
Use the final sort when there is no such stage. This reasoning is
pathwise for **any** consistent Q and any one matching of reversals.

The endpoint charges sum at most once because J is a matching. Hence

    Kn Σ_T a(T) s(T,P,Q)/|T| = Σ_{e ∈ J} l(e)
                             ≤ |J|/2 + W ≤ n/4 + W.

Taking expectations gives at most 3/(8K) for the mixed normalised
score. Just bounding the number of exceptional labels would not have
worked here. All of a small tree could lie in the exceptional set.

Finite minimax gives one mixture of learners against every test.
For detail, one can use rational test distributions and take limits
of payoffs. Prune redundant comparisons, fixing coins to obtain
deterministic trees of depth at most binom(n,2) on the finite order
space. Include their mixture index in the transcript, so the posterior
experiment is a mixture of their individual experiments. Mixtures
subject to the common expected cost bound form a compact polytope.
Thus the same inequality holds for real test distributions and the
finite game applies. The proof also works for real weights directly
in the free computation model.

## A sufficient target for the general conjecture

One can first make any prior-dependent preparation of expected linear
cost, then apply the theorem inside each resulting posterior. The tree
may depend on that first transcript. Its score bound then holds
conditionally, including for small or rare branches.

For example suppose for fixed ε,k, on every matroid and prior, such
a preparation and matching rule ensure the following. Every coupling
made by further comparison experiments followed by posterior resampling
with E |J| > n/256 admits a test chosen from the first transcript
with E[s/|T|] > ε. Then the theorem forces expected misses ≤ n/256
for the learner predicting G(Q). As in [posterior prediction](../prediction/POSTERIOR.md),
finite minimax on misses plus a small multiple of comparisons gives
a single randomised predictor for every input. Explicitly if expected
cost was ≤ Cn take the multiplier 1/(256C), C ≥ 1. The resulting
loss ≤ n/128 bounds both misses and cost, so [repair](../repair/PREDICT.md)
gives exact linear comparisons.

This target remains open. The statement also describes how a hard
coupling can evade the test. Even if we can choose a successful tree
for each individual pair of orders, we need a choice before seeing
those orders. [Translations](../rivals/RIVAL_SHIFTS.md) illustrate the value
of preliminary comparisons. Compare the [low-entropy graph test](../exchanges/EXCHANGE_PACKING.md)
and [adaptive list testers](ADAPTIVE_PACKING.md), which give other
restrictions on disagreement. Their couplings need not coincide.

[Lean](../../LinearMatroid/SharedReps.lean) checks the reversed mass and
matching sum inequalities in integer weight units. The posterior and
minimax arguments are written proofs.
