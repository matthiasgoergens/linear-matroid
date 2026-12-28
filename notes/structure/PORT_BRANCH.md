# Arbitrary branching with low-connectivity slot groups

A parent receives an unordered batch of contenders from each child.
A batch can be enormous and can survive many handoffs. What matters
here is how much the **number of slots usable by the parent** can
change when its other inputs change.

Use the [slot substitution tree](PORTS.md) with local quotient
pairs Q ≤ L, and a single root endpoint. For each slot group D
in each local endpoint M on E suppose

    λ(D) = r(D) + r(E−D) − r(E) ≤ k,    k ≥ 1.

This bounds the range of r(S+D)−r(S) for S disjoint from D, by
diminishing returns. Different endpoints may have completely
different ranges. In particular a group can be nearly free in L
and nearly all loops in Q.

**Theorem (written proof).** Given local endpoint minor solvers
costing A comparisons per remaining label, the expanded matroid
admits optimisation in O(n (A + log₂(k+2))) comparisons. The bound
allows arbitrary degree, height, slot counts and total forwarding
volume. It is deterministic with deterministic solvers or in
expectation with Las Vegas solvers on every order. As in the
[bounded-degree theorem](PORT_TREE.md), unweighted work is free.

In particular **binary endpoints suffice with k = 1**, provided
the local solver hypothesis holds. This gives linear comparisons
for arbitrary trees of graphic and cographic endpoints with the
required symmetries and quotient relations. It leaves the cost of
solving a single unrestricted binary matroid open.

## 1. Remove the small subtrees exactly

At the current call retain the vertices with at least 16k original
labels in their subtree. Sort each maximal omitted subtree once,
using public tie breaks. If the root was omitted, finish by greedy.
Otherwise use the two greedy answers of each omitted subtree to
make its lower winners permanent and replace its live difference
by actual labels in its parent's slots, as in [slot substitution](PORTS.md).
Each retained vertex now has private labels (including any such
replacements) and one slot group per retained child. There are at
most n private labels in total. The disjoint sorts cost O(n log(k+2)).

Let t count the leaves of the retained tree. Their original subtrees
are disjoint, so 16kt ≤ n. Mark **all** child edges at vertices with
at least two retained children. Their count e is at most 2(t−1),
since the sum of outdegree minus one over forks is t−1. A path
can be arbitrarily long and pays nothing in this count.

## 2. Replace one interaction

Use the [one-bit formula](PORT_TREE.md#4-one-bit-for-an-entire-group-of-interchangeable-slots).
At a vertex p = 0 selects L and p = 1 selects Q. Fix p at the
root. Bit x says whether a marked child group is full. Write
C(p,x,S) for the local cost, where S denotes every remaining
argument, including other child bits. Put

    α(p,S) = C(p,1,S) − C(p,0,S),
    b(p) = min_S α(p,S),     a(p) = max_S α(p,S).

Both b and a are nonincreasing in p by the quotient property.
The range a(p)−b(p) is at most k. Make two separate versions.

    lower   C(p,1,S) − (1−x)b(p) − kp
    upper   C(p,0,S) + x a(p) + kp

Both are submodular. The coefficient of x decreases with p, and
the remaining function is a slice of C plus a unary term.
Private label increments remain zero or one. The differences from C
are respectively

    (1−x)(α−b) − kp       in [−k,k],
    x(a−α) + kp           in [0,2k].

The first is nonincreasing jointly in all arguments. At fixed p
this follows from diminishing returns and α ≥ b. When p increases,
the bias pays for the entire possible upward jump. Symmetrically
the second is nondecreasing.

Repeat at each marked edge in both versions. Earlier separations
leave a slice of the original endpoint and terms independent of
the next group, so the same bounds apply. Differences telescope.

Each new two-bit term connects the child directly to a copy of p.
Distribute p through a binary tree of equality constraints (finite
penalties larger than the total range of other terms suffice).
The remaining central table at a fork has no child groups. At a
unary vertex it has at most one. The resulting incidence tree has
bounded degree, and every fixed-bit private problem is an endpoint
minor or empty. Apply [the tree theorem](PORT_TREE.md) twice for
O(n(A+1)) comparisons.

## 3. Why the two answers bracket the true basis

Let F be the original sum and G the lower sum, before introducing
equality copies. Write f,g for their minima over bits. For label
sets X ⊆ Y take bit vectors u minimising F at Y and v minimising G
at X. Submodularity of F and the decreasing difference give

    g(Y) + f(X)
      ≤ G(Y,u∨v) + F(X,u∧v)
      ≤ F(Y,u) + G(X,v) = f(Y) + g(X).

Thus every lower greedy increment is at most the true increment.
Interchanging roles proves the other inclusion for the upper
version. This holds on every prefix in the same strict order.
No prefix need actually be computed.

Pointwise the lower minimum differs from f by between −ke and ke,
and the upper by between 0 and 2ke. Subtracting empty values, the
two ranks differ by at most 4ke. Consequently the two returned
bases disagree on at most

    4ke ≤ 8kt ≤ n/2

labels. Contract the lower basis, delete everything outside the
upper basis and recurse on this minor of the **unperturbed** tree.
Add the contracted winners and the permanent choices from step 1.
The geometric sum proves the bound, using fresh coins for randomised
calls conditional on previous answers.

## 4. Closure needed by recursion

For one substitution contract a set H in the child and restrict
the rest to R. Write w = l−q, h = w(H) and g' = w(H∪R)−h.
The new child endpoints are the corresponding minors. Contract h
parent slots, keep g' others and delete the rest, identically in
both parent endpoints. Indeed the new child gap on X ⊆ R is
w(H∪X)−h. Inserting it in the new parent restores the old argument
w(H∪X) and subtracts the constant parent rank at h slots, exactly
the contraction formula after subtracting q(H) as well. Parent
private contractions and deletions commute with this calculation.
Apply from leaves to root. Quotients and remaining slot symmetries
survive. Connectivity of a surviving group cannot increase under
a minor. For deletion outside it this follows by diminishing
returns, for deletion inside by symmetry of λ between the two
sides, and for contraction by duality. Hence k and A persist.

## 5. Why binary groups work

In a binary representation λ(D) is the dimension of the
intersection of the spans of D and its complement. If D has rank
at most one we are done. Otherwise symmetry makes every pair in D
independent. A circuit meeting both sides must include **all** of
D. Indeed if it missed a slot, swap that slot with an included
one. Both circuits sum to zero over the binary field. Adding the
two equations makes the two slots equal, a contradiction.

Express a nonzero vector of the intersection in independent sets
on each side. The union of the two supports is dependent, hence
contains a crossing circuit. The D support must therefore be all
of D. The only possible nonzero vector is the sum of D, proving
the claim.

More generally suppose the local endpoints exclude the uniform
rank-two minor on q+2 elements for fixed q ≥ 2. After contracting
any subset of the outside, restriction to g interchangeable slots
is uniform of rank α. For g ≥ q+2 one cannot have 2 ≤ α ≤ g−q,
since contraction to rank two would leave at least q+2 slots.
As outside elements are contracted one by one, α drops by at most
one per step. It stays on one side of the forbidden interval.
Its range is at most q−1. Smaller groups have range at most q+1
trivially. Thus k = q+1 works, including over a fixed field of
order q where a plane has only q+1 one-dimensional subspaces.

## Formal scope

[PortBranch.lean](../../LinearMatroid/PortBranch.lean) checks monotonicity
and bounds for the two perturbations given the marginal range,
the meet/join projection inequality, the normalised rank estimate,
the fork and shrink arithmetic, and the discrete interval argument.
The tree construction, minor closure, representation arguments and
recursive algorithm are written proofs.
