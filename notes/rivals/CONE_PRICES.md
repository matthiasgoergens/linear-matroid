# Simultaneous pairing for any fixed number of chains

[Log prices](LOG_PRICES.md) give the sharp Θ(√k) loss for perfect pairings across k chains and a block predictor with the same dependence on k.

[Partial pairing](PARTIAL_FOREST.md) keeps only unknown comparisons and covers half the disagreements at constant loss for a fixed number of laminar families, even for masks that violate the known order.

Let X,Y be two bases of any finite matroid. Take k ≥ 1 chains of
subsets under inclusion. There is a distribution on bijections X → Y
for which **every** set A in those chains satisfies

    E[#pairs split by A] ≤ (k+1)√k (2 rank(A) − |X ∩ A| − |Y ∩ A|).

Common elements can be fixed. We impose no exchange feasibility or
prior comparison constraints. For k = 2 [two flags](TWO_FLAGS.md)
gives factor one deterministically, even on unions. The point here is
independence from the chain lengths for every fixed k.

## The price inequality

Write u_i for k arbitrary real scores on labels. Extend scores by
summation and write b_i(Z) = max_basis W u_i(W) − u_i(Z).
Let h be any score satisfying

    |h(a) − h(b)| ≤ Σ_i |u_i(a) − u_i(b)| = D(a,b).

We prove

    h(X) − h(Y) ≤ (k+1)√k Σ_i (b_i(X) + b_i(Y)).             (1)

To obtain the theorem, assign arbitrary nonnegative prices λ_A and take
u_i to be the sum of priced indicators in chain i. Nesting makes D
exactly the total price of separating sets. Greedy simultaneously
saturates all ranks along a single chain, so b_i is the sum of priced
rank deficits. By [metric assignment duality](../cuts/MASK_TRANSPORT.md)
the maximum left side of (1) is the minimum total pairing cost.
One can pair common labels with themselves by the triangle inequality.
Finite minimax applied to split counts minus the stated bounds, with
prices in the probability simplex, gives one distribution for all sets.

## A differential inequality for the best basis

Set c = √k and use x in real k-space and t real. Define

    F(x,t) = max_basis Z [t h(Z) − c Σ_i (1+x_i)b_i(Z)].

In particular F(x,0) ≤ 0 on the cube [−1,1]^k. This is the support
function f of the basis polytope applied to the label scores
t h + c Σ_i (1+x_i)u_i, minus an affine function. Smooth f by adding
independent Gaussian noise of standard deviation ε to each label score
and averaging. Keep the affine term unchanged. The resulting Fε
converges uniformly to F, since the expected sum of absolute noises
goes to zero for each fixed instance.

The Hessian of smoothed f is a graph Laplacian. Indeed f is lattice
submodular by integrating ranks of superlevel sets between common
score bounds, and averaging translates preserves the inequality.
Hence mixed derivatives are nonpositive. Adding a constant to all
scores shifts f by rank times that constant, so row sums vanish.
See [Gaussian cuts](../cuts/GAUSSIAN_CUT.md).

In the Laplacian quadratic form each edge contributes its nonnegative
weight times the squared difference of the direction across the edge.
Since (Δh)² ≤ k Σ_i (Δu_i)² on each edge, the chain rule gives

    ∂tt Fε ≤ Σ_i ∂ii Fε.                                  (2)

## Integrate on a cone with cubical sections

Write G = Fε. Multiply (2) by (1 − |t| − max_i |x_i|)₊ and integrate
over all variables. Only the compact cone contributes.

* At fixed x in the cube put R = 1 − max_i |x_i|. Integrating in t
  against the triangular weight gives G(x,R) + G(x,−R) − 2G(x,0).
* For direction i hold t and the other coordinates fixed. Put
  a = 1 − |t| and q = max_{j≠i}|x_j|, taking q = 0 in dimension one.
  Work where 0 ≤ q ≤ a. The weight as a function of x_i has a flat
  top on [−q,q] and slopes +1 and −1 on the two sides. Integrating
  twice by parts gives G at x_i = a and −a, minus G at q and −q.

The two outer contributions cancel **exactly**. Partition the x cube
by which coordinate uniquely maximises absolute value and its sign,
ignoring null ties. On each part substitute |x_i| = 1 − |t| for
each sign of t separately. The Jacobian in absolute value is one
and the remaining domain is precisely q ≤ a.

Thus the sum over i and signs of the integrals of G at x_i = ±q
against dt and the other k−1 coordinates is at most twice the cube
integral of G(x,0). Pass to the uniform limit. The right side is
nonpositive. The remaining measure has equal mass on either sign of
t. Conditional on either sign, x has mean zero by symmetry and |t|
has density proportional to (1 − |t|)^(k−1), hence mean 1/(k+1).
Test X in the defining maximum at positive times and Y at negative
times. Dividing by the mass of one half gives

    0 ≥ (h(X) − h(Y))/(k+1) − c Σ_i (b_i(X) + b_i(Y)),

as required. No smoothness of the limiting maximum is needed.

## Scope

[ConePrices.lean](../../LinearMatroid/ConePrices.lean) checks finite
rational algebra including the squared difference bound, the weighted
wave inequality, a hinge identity for the plateau and the final
cancellation and assignment implications under explicit hypotheses.
Smoothing, integration and minimax are written arguments.
[Tests](../../scripts/check_two_flags.py) enumerate assignments in
small weighted examples. This does not yet select which chains to use
or turn a cheap pairing into certified optimal memberships.
