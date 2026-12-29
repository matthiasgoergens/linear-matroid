# A random displacement matching pays for local competition

[Choosing the switch order](BATCH_BRIDGE.md) controls crossings on
several cuts. Two quotas force the square-root loss for uniform orders.

Fix the known comparisons P and any [independent batch](FRONT_EXACT.md)
of legal advances gaining d winners. Move only the d new winners W.
They all win and every stationary label can only lose. Write Y for
the d old winners lost in this restricted batch.

Turn on the switches W in a uniform random permutation. Match each
switch x to the old winner y displaced at that step. This is a
perfect matching from W to Y by [monotonicity](CUT_DECODING.md).
Every edge is a [possible exchange](../exchanges/SWAP_COMPONENTS.md).
Indeed one may slide x earlier one adjacent swap at a time until it
wins. The law uses no cuts and no information about which cuts we
will test.

For a cut A write R(A) for the range of its winner count over all
extensions of P. For y in Y let N(y) be any set of switches sufficient
to determine whether y has been displaced. For each y let b(y,A)
count members of N(y) on **y's own side** of the cut.

**Theorem.** The same random matching satisfies, for every cut A,

    E sum over crossing edges xy of 1/√(1+b(y,A)) ≤ 16 R(A).   (1)

The direction matters. An arbitrarily large number of competitors
on the opposite side need not increase the denominator at all.

For example, the [fair cube](RANGE_CUBE.md) pays √d per unit of
range and samples the switch contexts separately. Here we obtain
a single bijection. A common bound b on local counts for the cuts
used gives a charge of at most 16√(1+b) per unit of range. For
very small b the direct replay probabilities below give better
constants, including a factor one on each side when b = 0.

## What this says about linear comparisons

For an old winning step y with prefix I let C(I,y) be its component
in the matroid after contracting I and restricting to available
labels. For a cut A let k(I,y,A) count labels of that component on
y's side, including y. This can be computed before further queries.
Suppose nonnegative cut weights satisfy for every such step and
every x in C(I,y) other than y

    Σ_{A separating x,y} w_A / √k(I,y,A) ≥ 1.

Then the maximum possible gain D of any independent batch satisfies

    D ≤ 16 Σ_A w_A R(A).                                      (2)

Indeed y's predecessors in the switched order consist of I plus
the active switches crossing y. Each crossing switch is available
at I since it can move alone. Only those in C(I,y) can change y's
increment, so take these switches as N(y). A matching edge uses
one of them, and 1+b ≤ k. Sum (1). All tests in (2) are unweighted.
One may restrict C to the switches that can actually cross in a
given batch when bounding that batch. A component is a clique in
the possible-exchange graph, since contracting the other members of
a circuit witnesses the edge.

In particular an ordinary fractional cover of possible exchanges
of cost K = Σ w_A R(A) gives D ≤ 16√s K when every contributing
side at a winning step has at most s labels from that component.
This bound is useful when s is small compared with the support size
and total weight penalties in [cut prices](CUT_PRICES.md). One can
also restrict the constraints to steps with k small and pay for
uncovered victims separately, one per victim.

By [aggregating wins](../general/GROUP_FUTURE.md), to get exact
expected linear comparisons it suffices on every minor to learn P
in expected linear comparisons with the right side of (2) bounded
in expectation by O(n/(H log₂(2H))), H = 1+log* n. We do not
have such a preparation in general. The matching here concerns a
batch of simultaneous moves. It does not compare two arbitrary
possible answers or assert that querying its pairs learns membership.

## Replay one side

Fix a side A. Pick θ uniformly in [0,π/2] and independently switch
on each label in W ∩ A with probability sin² θ conditional on θ.
Keep these bits fixed. Compare two completions, with all switches
outside A off and with all of them on. Say a victim y in A is hit
if it goes from winning to losing. At most R(A) victims are hit in
any replay. Indeed the switch winners in A are unchanged and the
other labels in A can only lose.

For one particular pattern on b specified bits having a ones, its
probability under this rule is at least

    max_{0≤p≤1} p^a (1−p)^(b−a) / (8√(1+b)).                  (3)

For b = 0 the probability is one. Otherwise the maximum in angular
coordinates is at sin² θ₀ = a/b. By symmetry take θ₀ ≤ π/4. On the
interval from θ₀ to θ₀+1/(4√b) the log likelihood has derivative
zero at the start and second derivative

    −2a/sin² θ − 2(b−a)/cos² θ ≥ −6b.

The first ratio without its factor two is at most b (omit zero
terms). The second is at most 2b since cos θ / cos θ₀ is at least
cos(1/4)−sin(1/4) ≥ 23/32 > 1/√2. The likelihood is therefore
at least exp(−3/16) ≥ 13/16 times its maximum throughout. Integrate
with density 2/π to obtain (3).

## Why the common replay suffices

Generate the matching by independent uniform arrival times in [0,1].
Fix y in A and condition on **all outside times**. For each outside
switch x at time p, consider patterns on the b same-side neighbours
of y. Call a pattern successful for x if, holding it fixed and turning
the outside switches on in their fixed order, x is the first one
to displace y. If y is already lost at the start there is no success.

The pattern families for different x are disjoint. This is essential
because we evaluate them at different times. In the original random
matching, x displaces y exactly when the pattern just before p is
successful for x. That pattern has independent Bernoulli(p) bits.
This equivalence uses only that displacement is a function of the
current switch set and is monotone.

Under the replay any successful pattern hits y. By (3) its probability
is at least 1/(8√(1+b)) times its probability at the corresponding
outside time. Sum over the disjoint patterns and average over outside
times. Thus

    Pr[y matched across A] / √(1+b(y,A)) ≤ 8 Pr[replay hits y].

Sum over victims in A and repeat for the complementary side. Both
ranges are equal because all bases have the same size. This proves (1).

The local count can even be a decision-tree depth. Given the outside
order, use any binary tree reading same-side switch bits to identify
the first outside trigger or report none. Each successful leaf fixes
only the queried bits. Apply (3) to that leaf and use its depth in
place of b for that realised matching edge, without repeated queries.
These are hypothetical switch bits in the proof, free of weight
comparisons.

## Checks

[Lean](../../LinearMatroid/ReplayCuts.lean) proves the deterministic
range charge directly for the matroid scan and the replay implication
given agreement on the sufficient bits. The probability estimate,
matching argument and resulting cover criterion are written proofs.
[The exact checker](../../scripts/check_replay_cuts.py) compares the local
crossing probability and replay probability on all 2,818 nonconstant
monotone predicate and side choices with one through four switches.
