# Round arbitrary marginals at every slack scale at once

[Five references](../prediction/PAID_BOX.md) use paid samples in arbitrary contractions and allow exact agreement on every common tight set after comparisons.

Let p be any mixture of basis indicators of an n-element matroid.
It might be the membership probabilities of an unknown optimum.
Write f(S) = r(S) − p(S) and gap(B,S) = r(S) − |B ∩ S|.

**Theorem.** There is a single basis B with

    gap(B,S) ≤ 3√(n f(S))          for every S.

This generalises [public density](PUBLIC_DENSITY.md) from uniform
marginals and one prescribed tolerance. The square root is sharp up
to constants by the example there. We need no weight comparisons.
The basis need not be in the support of the particular mixture.

In fact, for **any positive integer k** there is a list of k bases,
allowing repetitions, with the following simultaneous properties.

1. Each label i appears either floor(k pᵢ) or ceil(k pᵢ) times.
2. For every S and every dyadic integer h = 1,2,4,…,

       Σ_j gap(Bⱼ,S) ≤ h k f(S) + d/h,                        (1)

   where d ≤ n is the dimension of the smallest face containing
   kp in the boxed polytope below.
3. The same inequality holds for every utility vector u in [0,1]ⁿ.
   Replace gap by max_C u(C) − u(Bⱼ) and f by max_C u(C) − u·p,
   with maxima over bases. Sets are the special case u = 1_S.

For k f(S) ≤ n the sum is at most 3√(nk f(S)). For positive slack
take the first dyadic h at least √(n/(k f(S))), and for zero slack
let h grow without bound. The list is fixed before choosing the
test, scale or utility. Equation (1) also applies with d replaced by
the number of nonintegral k pᵢ, which can be much smaller than n.

[The comparison application](../prediction/TWELVE_BASES.md) puts
both polarities of every label into a fixed list of twelve bases.

## Split through the centre

For any bounded polytope P and x in P let D(x) be the dimension
of the minimal face containing x. Take an extreme point (y,z) of

    y,z in P,        y + z = 2x.

Then both minimal faces lie inside the face of x, and

    D(y) + D(z) ≤ D(x).

Indeed a nonzero common direction of the two child faces would
permit a small perturbation in both signs, moving y and z oppositely.
This contradicts extremality since each point is relatively interior
to its minimal face. The two direction spaces thus have direct sum
inside the parent direction space.

Follow the child of smaller dimension, resolving ties arbitrarily.
Repeat to a vertex v and then stay there. At step t the point x_t
has dimension at most d/2^t, where d = D(x). For **every**
nonnegative affine loss L on P we have L(x_t) ≤ 2^t L(x), simply
because the other child's loss is nonnegative.

If the variation of L on every face is at most its dimension,
then v stays in the face of x_t and hence

    L(v) ≤ 2^t L(x) + d/2^t.

No union bound over the losses occurs. The dimension halves even
when each split is very far from a coordinatewise rounding.

## Why travel costs at most dimension

Use the polytope P given by

    x(E) = k r(E),     x(S) ≤ k r(S) for every S,
    floor(k pᵢ) ≤ xᵢ ≤ ceil(k pᵢ).

It contains kp. At a relative interior point of any face, the
tight rank sets contain the empty and full sets and are closed
under union and intersection by submodularity. Take a maximal
chain of them. Every tight set is a union of the chain differences.
Otherwise intersect it with the upper endpoint of a split
difference and adjoin the lower endpoint to refine the chain.

Freeze all coordinates tight at a box endpoint. In each chain
difference the remaining coordinates have a fixed **integer**
sum. These equations describe the affine hull, since they imply
every tight equality and the other inequalities have slack.
Thus a class with m > 0 free coordinates contributes m−1 dimensions.
In particular vertices are integral.

Between two points of the face the total increase in a class is
equal to the total decrease. Each coordinate varies by at most one.
For m ≥ 2 the common total is at most floor(m/2) ≤ m−1. For m = 1
there is no movement. Thus any utility in [0,1]ⁿ varies by at most
the dimension, as required.

At an integral vertex v make vᵢ parallel copies of each label.
The rank inequalities let us partition these copies into k independent
sets by matroid partition, since any subset of copies with support S
has size at most k r(S). Total size forces k bases. The affine loss
k max_C u(C) − u·x is nonnegative throughout P by the greedy prefix
formula applied to the rank constraints. At v it is the sum of the
individual losses. This proves (1).

## Random rounding with adaptive tests

There is also one distribution on lists satisfying the box counts
and preserving p exactly in expectation after choosing a uniform
entry. It obeys

    E Σ_j gap(Bⱼ,S) ≤ h k E f(S) + d/h                         (2)

even if S is chosen **after seeing the whole list**. The same holds
for adaptive utilities. Here h is fixed outside the expectation.

At each split follow a fair coin. Expected dimension after t steps
is at most d/2^t. Thus a vertex is reached almost surely, and the
mean vertex is kp by bounded convergence. For the eventual test,
its loss at x_t is still at most 2^t times its root loss, pathwise
for every test at once. Charge the remaining travel by D(x_t)
and take expectations. For k = 1 one can equivalently write

    E max_S [gap(B,S) − h f(S)] ≤ d/h.

The two statements have different quantifiers. The deterministic
vertex satisfies the bounds pointwise, while the fair walk preserves
the marginals and pays for adaptive tests in expectation.

[Lean](../../LinearMatroid/FaceRounding.lean) proves the all-scales
vertex result and adaptive test inequality from the abstract split
and travel conditions, and checks a class travel bound. The face
geometry, matroid partition and probabilistic interpretation are
written proofs.
