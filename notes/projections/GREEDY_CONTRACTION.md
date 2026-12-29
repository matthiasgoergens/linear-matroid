# Choose fractional contractions by running greedy on another matroid

[Expected residual rank](RESIDUAL_PROFILE.md) strengthens the fractional test and characterises worst-order variation within a factor of two.

In [rank paths](RANK_PATH.md), independent packets choose the
contractions. Here we can enforce a matroid constraint on the
**choice of packets**. With singleton packets we can prescribe
any feasible marginal probabilities at fixed contraction rank.
This gives a test involving only the target rank function, the
winner set and a fractional vector.

## A test for a rank saving

Let A have rank s and true minimum basis W under a strict order.
Choose an integer 1 ≤ k ≤ s and any point x in the convex hull of
the indicators of independent k-sets. For a set S write x(S) for
the sum on S. Define

    δ(x,W) = min over H ⊆ W, |H| = s−k
                 max over S ⊆ A [x(S) + |H ∩ S| − rank(S)].

This is nonnegative by taking S empty. Given x, we can split the
exact problem into two successive minor solves on subsets of A
with **expected sum of ranks at most**

    s − δ(x,W)² / (2k).                                         (1)

The additional work costs expected O(|A|) comparisons. We need
neither W nor δ. Choose x before drawing the random priorities.
Unweighted computation, including the design of a finite sampling
law, is free.

For example take s disjoint parallel classes, s even, and distribute
half a unit of x uniformly in each class. This is feasible by
choosing half the classes and a uniform representative in each.
Every H of size s/2 from W overloads the union of its classes by
s/4, even if x gives tiny mass to every individual winner. For
a uniform matroid the same test can be weak. With x uniform of
total k, the maximum overload for any H is exactly k(s−k)/|A|
by separating sets of size at most s from larger sets.

## Draw and release

Take any auxiliary matroid N of rank k on packet IDs. Give its
IDs independent random priorities, with arbitrary individual laws
and public tie breaks. Use greedy on N to select a basis B. Packet
i specifies a fixed subset Pᵢ of A, possibly overlapping other
packets, of rank at most b. Put

    C = union of Pᵢ for i in B, plus optional fixed contractions,
    Dᵢ = same union omitting the term i,
    F(C) = free winners of A/C, excluding the contractions,
    Z = union over i in B of F(Dᵢ) − F(C).

For every contraction, F(C) is contained in W by the greedy prefix
test. Releasing constraints can only enlarge the free answer.
Solve A/C, then find all the extra winners Z. In the second solve
forget C and contract F(C) ∪ Z in A. Adjoin those forced winners.
The two ranks sum to exactly s−|Z|. For singleton packets, a rank
drop of one gives one extra winner, the cheapest possible augmentation
of the already known free winners in A/Dᵢ. A single batch of set
minima suffices. For packets use [batch correction](../batches/BATCH_CORRECTION.md)
as in the rank path algorithm. The rank drops sum to at most s, so
the extra expected cost is O(|A| log₂(2+bs/|A|)) for nonempty A.

Let C' be an independent draw on the same fixed input. Write

    g = E |F(C') − F(C)| = Σ_y μ_y (1−μ_y),
    μ_y = Pr[y ∈ F(C)].

Then

    g² ≤ 2 b k E |Z|.                                           (2)

Indeed redrawing priority i either leaves B unchanged or exchanges
one selected ID j for one unselected ID. Moving i earlier can only
turn off other greedy decisions, and equal cardinalities force the
single exchange with i entering. Moving later reverses this. Any
new free winner on the redraw therefore lies in F(Dⱼ) − F(C), since
the new contractions contain Dⱼ. In particular all redraws together
can expose only members of Z, even redraws of **unselected** IDs.

Let h_y be the sum over coordinates of conditional redraw probabilities
of y newly entering F. Apply the [one-sided product inequality](../sampling/GROUP_VICTIMS.md#a-one-sided-inequality-for-arbitrary-product-spaces)
to the indicator of absence. Then

    g ≤ E Σ_y √h_y ≤ √(E|Z| · E Σ_y h_y).

A changed draw adds at most b free winners. Summed over coordinates,
the expected number of changes is at most 2k, because i must be
selected either before or after its own redraw. More precisely it
is at most twice the sum of pᵢ(1−pᵢ) for inclusion probabilities pᵢ,
by conditioning on all other priorities and using concavity. This
proves (2). The product inequality applies to continuous priorities
as well by finite discretisation for atomless laws, or directly by
the same integral proof. Only finite laws are needed below.

### Packets with fixed total contraction rank

If r(C) is constant on the support we can replace bk in (2) by

    E Σ_{i in B} [r(C) − r(Dᵢ)] ≤ r(C) − r(fixed contractions).

Indeed split the redraw gains into coordinates i leaving B and
coordinates i entering B. Redrawing one coordinate is reversible.
Since |F| is constant, the numbers of new winners in the two
directions of each swap are equal. The two parts therefore have
equal expectation. In the leaving part each selected i contributes
at most its rank drop by the release witness above. Sum and apply
the disjoint charge of [rank paths](RANK_PATH.md#one-draw-many-releases),
extending a basis of the fixed contractions to a basis of C.
This affects the variation bound only. The cost of recovering
the actual extra winners still depends on packet ranks. For varying
r(C) reversibility alone does not equate gains with losses on a swap.

## From a fractional vector to a finite sampler

Take singleton packets and N the rank-k truncation of A. We show
that the inclusion probabilities can approach x arbitrarily closely
with independent finitely supported priorities. Give each basis
indicator v the score (a+U)·v with independent uniform noises Uᵢ
on [0,1] and choose the maximum by greedy. Put

    J(a) = E max_v (a+U)·v − a·x.

The maximum is unique almost surely. The derivative in coordinate i
is its inclusion probability minus xᵢ, by bounded convergence since
the difference quotients before subtracting xᵢ lie in [0,1].
Also J ≥ 0 by convexity of the feasible hull and U ≥ 0. Minimise
J(a) + ε ‖a‖²/2 on the whole space. It is continuous and coercive.
At its minimum the gradient of J has norm ε ‖a‖ ≤ √(2ε J(0)).
Thus the marginals tend to x without a relative interior assumption.
Discretise the independent scores with a sufficiently fine finite
grid. Almost surely all strict priorities eventually agree, so
the approximation persists. This is an existence argument, with
no access to the input weights.

For any fixed H of size s−k from W and every S, disjointness and
independence of C and F(C) **as parts of one basis** give

    |C ∩ S| + |H ∩ S| ≤ rank(S) + |H − F(C)|.

Take expectations over C with inclusion vector p. Maximise over S
before averaging over the independent H = F(C'). Hence δ(p,W) ≤ g.
Equation (2) with b = 1 gives (1) for p. Pass to a convergent
subsequence of the laws on the finite set of bases. The inequality
persists for x since δ is continuous, and the same limiting law works
for **all orders simultaneously**. The final law need not be generated
by independent priorities. For rational x one may simply find a
rational law by linear feasibility, imposing the marginals and the
lower bound on E|Z| for each order. All coefficients for (1)
come from enumerating unweighted hypothetical orders.

## What would suffice

Use the [quarter step](../repair/RANK_LIST.md#first-sample-then-choose-a-reference)
on an n-label problem of rank r with ordinary exact comparison rate L.
Apply this result on the random quarter A, allowing x and k to depend
on any preparation of expected cost O(n+Lr). With no contraction
assign zero saving. If on all minors

    r − E s + E[δ(x,W)²/(2k)] ≥ α r

for fixed α > 0, exact optimisation takes expected O(n+Lr).
Indeed the two recursive grounds have expected total size at most n/2,
their expected rank sum is at most (1−α)r, and the quarter filter
and final ordinary solve cost O(n+Lr) in expectation. Sum over
generations. The same proof accepts the packet saving from (2)
if preparation and batch costs fit.

Conversely on the [divergent rank-ratio records](RANK_PATH.md#a-uniform-conclusion-along-a-path)
any such choice must have E δ(x,W) = o(r), by (1), the record
inequality and k ≤ r. Thus almost all the fractional capacity in
the complement of x must admit an integral filling by true winners
up to o(r) worst rank violation in expectation. The filling can
depend on the weights. This conclusion concerns a possible gap in
the rank-sensitive bound. It does not follow just from failure of
general expected linearity.

[Lean](../../LinearMatroid/GreedyContraction.lean) verifies priority
monotonicity, single-exchange counting, the redraw witness, rank
drop and pointwise overload. The probability, rounding and recursion
are written arguments. [The checker](../../scripts/check_greedy_contraction.py)
tests all 4,624 pairs of labelled four-element matroids with uniform
random auxiliary orders. Simultaneous relabelling fixes the target
order. In 1,395 pairs every selected basis is independent in the
target, and 517 of those have positive fractional defect. It checks
(2) and the overload bound for the sampled marginals, not priority
fitting for an arbitrary x.
