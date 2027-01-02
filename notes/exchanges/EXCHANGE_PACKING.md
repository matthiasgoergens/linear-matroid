# How widely must the disagreements spread?

[Spectral packing](PRIVATE_SPECTRAL.md) forces high marginal partner entropy even conditional on one complete input order if the general linear conjecture fails.

[Frame routes](../adaptive-tests/FRAME_ROUTES.md) use the feasible matching after a small row projection to localise disagreements in graphic and frame matroids.

[A weighted extension](../rivals/CHAIN_RIVALS.md) bounds the price of a perfect feasible inversion matching on a chain of common ideals.

[Testing disagreements on trees](../trees/TREE_PACKING.md) gives a single
posterior coupling on arbitrary matroids that hides inversions from
every fixed tree, even with extra true comparisons chosen in hindsight.

[A cube mixture](../lower-bounds/CUBE_ENTROPY.md) defeats every fixed graph with
linear orientation entropy even conditional on the answer, while
adaptive optimisation costs linear comparisons on average.

**Update.** [Adaptive packing](../trees/ADAPTIVE_PACKING.md) makes one
coupling resist all inexpensive adaptive list algorithms at once.

A basis can be checked once we know which comparisons matter. The
[graph entropy theorem](../entropy/STAR_ENTROPY.md) lets us learn many possible
checks together. Here is a dual way to look for such a graph.

If no graph of small entropy predicts the answer well, we can couple
two orders with **many different winners**, yet distribute their
disagreements so that **every graph** catches few of them relative
to its entropy. One coupling works for all graphs. Moreover we can
insist that every matched disagreement be an actual exchange at
the first optimum.

## A feasible inversion matching

Let G,H be the minimum bases in strict orders P,Q respectively.
There is a perfect matching of G − H to H − G such that for every
matched b,x

    G − b + x is a basis,      b < x in P,      x < b in Q.

This adds feasibility on one side to [inversion matching](INVERSION_MATCH.md).
We do not require feasibility at H for this same pairing.

**Proof.** Restrict to G ∪ H. The optima persist since both survive.
Take any S ⊆ G − H and contract G − S. In order Q all of S still
lose, since the greedy tests see supersets of their old predecessors.
The remaining rank is |S|. Consequently |S| distinct outsiders in
H − G win. Each such x must beat some member b of S in its fundamental
circuit at G. Otherwise the contracted labels and the cheaper members
of S would already span x. Thus b is exchangeable and x precedes b
in Q. Optimality at G forces b before x in P. This proves Hall's
inequality for every S, using the [threshold witness argument](../prediction/THRESHOLD_LIST.md).

## The finite test

Fix any prior on orders and write G(P) for the optimum. For a graph D
of requested pairs write X_D for its directions. Let Z be **any** side
variable jointly distributed with the order, for example G itself.
The algorithm need never see Z. Set

    h(D) = H(X_D | Z).

Fix a budget b > 0 in bits. Consider this elementary experiment on
a graph D of h(D) ≤ b. Learn X_D and draw a fresh order Q from the
posterior given just X_D. Predict G(Q). Its expected misses are

    m(D) = E |G(P) − G(Q)| = E ∑ᵢ pᵢ(1−pᵢ),

where pᵢ are posterior membership probabilities. Taking the most
likely rank-many labels can only improve that prediction. The cost
of the experiment under the prior is O(n + H(Z) + b) comparisons,
since H(X_D) ≤ H(Z) + h(D). The posterior ignores the internal
comparison trace.

For every pair P,Q fix **any** rule choosing a feasible inversion
matching J as above. The rule can even optimise a prescribed criterion
after seeing both orders. For a graph D let J(D) count matched pairs
in D, ignoring their direction.

**Packing theorem.** There exists a mixture of the above experiments,
using only graphs with h ≤ b, whose joint law of P,Q satisfies

    E |J| ≥ min_{D : h(D) ≤ b} m(D),
    E J(D) ≤ (n/b) h(D)                       for every graph D.     (1)

In particular P and Q have the same marginal law and are exchangeable.
The matching need not be symmetric. The bound holds simultaneously
over graphs for the fixed rule. It does not permit choosing a different
matching rule after seeing which graph is being tested.

### Proof by fractional covering

Take the union D₀ of all zero-entropy graphs. Its conditional entropy
is zero by subadditivity. Include D₀ in every experiment, at no
conditional cost. It catches no inversions between the resulting orders.

Play a finite game. The learner selects an experiment, the tester
a graph D with h(D)>0. The learner minimises E J(D)/h(D). If no such
test exists, learning D₀ solves everything. Otherwise fix any mixture
of tests with probabilities a_D. Put load

    l_e = ∑_{D containing e} a_D / h(D)

on each pair. Select L consisting of D₀ and all pairs of load ≥ 1/b.
Then h(L) ≤ b. Indeed order all pairs with L first and write c_e for
the entropy of direction e given Z and all previous directions.
By the chain rule ∑_{e in L} c_e = h(L). Also c_e = 0 on D₀ and
∑_{e in D} c_e ≤ h(D), since extra conditioning can only help. Hence

    h(L)/b ≤ ∑_e c_e l_e ≤ ∑_D a_D = 1.

Learn L. Every matched pair reverses between P and Q, so is outside
L and has load below 1/b. On each realisation the weighted test
score is ∑_{e in J} l_e ≤ n/b. Finite minimax now gives (1). The
size bound holds for every mixture of the allowed experiments.

The strategy uses only free computation to choose L or the minimax
mixture. In fact (1) is useful in reverse. Show that every such
coupling with many disagreements overloads **some** graph, and an
inexpensive prediction follows without having to guess that graph.

## An exponential lower bound on partner lists

Give each label any list of d possible partners. Let D be the union
of these pairs. Even though some vertices can have unbounded degree,

    h(D) ≤ H(X_D) ≤ ∑ᵢ log₂(1+degree_D(i)) ≤ n log₂(1+2d).

Indeed an acyclic orientation is determined by its indegrees. The
edges differing between two orientations with equal indegrees would
form a balanced directed graph and hence contain a directed cycle
if nonempty. Apply the arithmetic-geometric mean inequality.

For b = K n the coupling therefore satisfies

    E J(D) ≤ n log₂(1+2d) / K.                                  (2)

If the expected distance is at least δn and log₂(1+2d) ≤ δK/2,
at least δn/2 pairs in expectation escape **both endpoints' lists**.
The lists may be chosen knowing the entire coupling. For example
choose the d most likely partners of each label, counting a label
with no partner as unmatched. Each omitted partner has probability
at most 1/(d+1). Counting both ends, the sum of individual partner
entropies (including the unmatched symbol) is at least
δn log₂(d+1). This is a marginal sum, not joint entropy.

## Consequence for the main conjecture

Take [hard split priors](../rivals/HARD_SPLITS.md) if the linear bound fails.
There V = ∑ pᵢ(1−pᵢ) ≥ δn for some fixed δ > 0. Any O(n) expected
comparison preparation moves the marginals by o(n) in expected total
squared distance. Thus expected remaining variance is V − o(n).

In fact the budget can be proportional to the record comparison
rate R of that argument. For any experiment of mean cost C, with
transcript T, write V_T for posterior variance. Then

    V − E V_T ≤ C/R.

Indeed follow the experiment by an optimal conditional tree. At a
record instance RW ≤ C + R E W_T. Every statistic in W decreases
on average by conditioning (or stays constant). The increasing
concave transform g has slope at least one, so the variance term
alone gives W − E W_T ≥ V − E V_T.

Set Z = G and K = c R. All experiments with b = Kn cost at most
A(2+K)n for an absolute A. Choose c sufficiently small compared
with δ/A. For sufficiently large R the minimum m(D) is at least
δn/2. Thus (1) gives Ω(n) feasible inversions, yet every graph
with O(n) bits of entropy **even conditional on the unknown basis**
catches only O(n/R) of them. By (2) even partner lists of size
2^Ω(R) with suitably small exponent miss linearly many pairs.

There is a conditional version. First perform any fixed linear-cost
preparation T. Apply the theorem separately in each posterior with
Z = G and budget Kn. The two orders share T, and the graphs and
partner lists may be functions of T. The same variance argument
applies on average since the extra O(n) cost loses only O(n/R)
variance. One coupling is not asserted to work for all preparations.

This is a necessary condition for hardness. It does not rule out
such couplings on arbitrary matroids. In particular we cannot charge
a graph chosen using the hidden basis at its conditional entropy.
Only the **cost** may use that conditioning.

## Formal scope

[Lean](../../LinearMatroid/ExchangePacking.lean) proves the Hall inequalities
on the restriction to the two bases from the basis rank and fundamental
support hypotheses. It checks the weighted double counting, fractional
cover and avoidance inequalities in integer units. Hall's theorem,
entropy, minimax and the asymptotic consequences are written arguments.
