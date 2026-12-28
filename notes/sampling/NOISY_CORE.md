# A majority can afford mistakes

[Thinned repair](../repair/THINNED_SQUARE.md#noisy-auxiliary-matroids) reduces
the sufficient error penalty from 12 to 32/5.

[Joint seeds](../exchanges/JOINT_SEEDS.md) give an exact test for the worst
disagreement of two greedy answers after any comparison transcript.
Lean verifies the hitting set and parallel closure characterisations.

[Critical density](../prediction/CRITICAL_DENSITY.md) gives a uniformly dense
hard sequence if linear optimisation fails. Even an auxiliary problem
whose winners almost all lift cannot gain a linear rank excess.

The [auxiliary matroid](../pivots/IDEAL_CORE.md) reduction asks for another
matroid whose greedy winners are all true winners. We can allow errors
even in that inclusion. One consequence is a criterion involving only
posterior membership probabilities and ordinary matroid ranks.

Orient for minimum weight and rank r ≤ n/2, using the reversed dual
if needed. Use the same public tie breaking throughout. Fix an integer
d ≥ 1. Consider just instances with

    n < 1152 d r.

**Sufficient condition.** In expected O(n) weight comparisons on each
order, choose U and any matroid N on U of rank w ≤ r. Write h = |U|−w,
let F be the true optimum of N and G the original optimum, and put
e = |F outside G|. It suffices that

    E[w − h − 12e] ≥ r/d.                                    (1)

Then exact optimisation on arbitrary matroids costs expected O(n)
comparisons on every order. The algorithm choosing N need never learn
F, G, e or a single certified membership bit. The score can be negative
on individual runs. Multiple disjoint auxiliary problems can be offered
as their direct sum, with additive scores if their total rank fits.

The [earlier noisy step](../certificates/NOISY.md) predicts individual winners directly.
Here we can give an unresolved problem instead. The added freedom costs
us a recursive call. The analysis below charges that call by its corank.

## Recursing to predict

Build a rank-sized prediction. Always orient to the smaller rank and
complement the result on undoing duality. The error is the number of
false positives. For equal sizes this is unchanged by complementation.

* If n ≥ 1152 d r, guess any r labels and stop.
* Otherwise choose N as in (1). Recursively predict w labels Y for N.
* In the original matroid contract Y and **truncate to rank r−w**.
  Recursively predict r−w labels Z there. Return Y ∪ Z.

The cap matters. Y can be dependent, so the rank after contraction
can exceed r−w. It cannot be smaller. The residual greedy solution H
is the first r−w winners after contraction. Each is a global winner,
since a label increasing rank over Y and its remaining predecessors
also increases rank over just its original predecessors.

Consequently the parent error is at most

    |Y outside F| + e + |Z outside H|.

This is pointwise even though H depends on Y. No independence of
the two errors and no assumption about efficient feasibility tests
are needed. The predicted labels are never forced in the exact solver.

## Charging the whole prediction tree

Use Φ = n + 96 d min(rank,corank). At an internal call the first
child costs at most w+h+96dh and the second at most n−w+96d(r−w).
Their sum is bounded independently of which Y is returned. The
expected decrease is at least

    96 d E[w−h] − E h ≥ 95 r + 1152 d E e,

since (1) implies E h ≤ E w ≤ r. At a terminal call Φ pays 1152 d
times its worst possible error r, leaving at least 96 d r. For the
work bound it also suffices separately that a terminal call releases
its entire potential.

For precision about termination, first cut the recursion at depth j
and return arbitrary rank-sized guesses at that frontier. Fresh coins
are used for each call. By induction the expected sum of sizes through
depth j is at most (1152d/95) Φ at the root, uniformly in j. The
frontier costs just its size, and the expected saving at each internal
call is at least 95n/(1152d). This induction conditions on the first
child's result before charging the second. Couple the cut runs to the
unbounded depth-first execution. To reach depth j requires at least
j nonempty calls, so the probability of reaching it tends to zero.
The runs thus stabilise almost surely, with finite expected total size
by Fatou's lemma. Equivalently the expected frontier potential decays
geometrically, since Φ ≤ (1+48d)n and the same conditional decrease
applies at every call with either child's allowed input.

For the error bound, charge only internal e and natural terminal
errors through depth j. Induction bounds 1152 d times their expected
sum by the initial Φ. Pass to the stabilised tree by nonnegativity.
The resulting expected number of misses is at most

    (1+48d)n/(1152d) ≤ 49n/1152.

Use [fresh prediction and square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
with rates 2/7. The expected total size of the exact solver's children
is at most

    (4/7 + 10 · 49/1152)n = (4019/4032)n.

This strict contraction proves the claim. The constants were chosen
to make the penalty per error small, at the expense of the work factor.

## A test using only membership probabilities

Take N to be the ordinary restriction to U. All global winners in U
survive restriction, so e = r(U) − |G ∩ U| exactly. Given a prior
on input orders and a comparison transcript, let p be the posterior
vector of winning probabilities. The best conditional expected score
over restrictions is

    D(p) = max_U [12 p(U) − 10 r(U) − |U|].                    (2)

This can reward a substantial set of labels even if no one label has
winning probability above 11/12. For example, consider the direct sum
of uniform matroids of ranks 3 and 1 on four labels each under a
uniform random order. The first four labels score two together, while
each singleton scores less than zero. On the same matroid under any
prior, the rank of that block is always filled.

There is a geometric formula. Let B be the convex hull of indicator
vectors of bases. Then

    D(p) = min_{b ∈ B} Σᵢ max(0, 12pᵢ − 1 − 10bᵢ).            (3)

Indeed, write the sum as a maximum against coefficients tᵢ in [0,1].
Exchange min and max by finite minimax on bases and subsets. For fixed
t we subtract ten times the maximum t-weight of a basis. Greedy fills
the rank of every superlevel set Uₛ = {i : tᵢ ≥ s} simultaneously.
Thus the objective is the integral over 0 < s ≤ 1 of the expression
in (2) for Uₛ. Its maximum is attained at an indicator vector.

For n = 2r the signed differences in (3) sum to zero. In particular

    D(p) = 6 · distance₁(p, (1/6)·(1/2,…,1/2) + (5/6)·B).

At zero score the marginals can be moved 20 percent farther from
the all-half vector while remaining feasible basis marginals. This
is a statement about marginals only. It does not decompose the actual
law of the answer into a uniform component and a residual law.

## An equivalent distributional target

For some fixed integer d ≥ 1 and constant C, suppose for **every**
prior in the rank range above there is an experiment costing at most
Cn comparisons in expectation with

    E D(p after the experiment) ≥ 2r/d.                        (4)

This suffices for the general conjecture. At each leaf choose an
attaining restriction. Give the maximising player payoff equal to
its realised score minus λ times the cost, with
λ = 1/(1152 C d²) for C ≥ 1. Under each prior this pays at least
r/d. Eliminate repeated comparisons, complete impossible branches
arbitrarily, and fix the coins to attain at least the mean payoff.
Finite minimax gives one mixture paying at least r/d on each order.
The score is at most r, so expected comparison cost is O(n) on each
order too. With integer C the game uses rational data and can be solved
by free unweighted search. This is (1). Conversely an exact solver
gives score r using U = G, so (4) holds for d ≥ 2.

Hence if linear comparisons fail, for every d ≥ 2 and every C there
is a fixed prior in this range under which **every** Cn-expected-cost
experiment keeps the mean excess in (3) below 2r/d. This includes
adaptive experiments tailored to that prior. The missing step is to
escape this region for every prior, or exploit additional structure
of a prior confined to it. The hard prior need not have n = 2r.

## Formal scope

[Lean](../../LinearMatroid/NoisyCore.lean) constructs the residual rank
function, proves its rank given the cardinality bound on contracted
rank, lifts its winners, proves the two-child mistake bound and the
restriction identity, and checks the scalar potential and repair
inequalities. The recursion, expectation argument and minimax
identities are mathematical proofs here.
