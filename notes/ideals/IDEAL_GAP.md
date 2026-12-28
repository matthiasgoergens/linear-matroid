# Small rank errors on possible prefixes suffice

[Signed predictions](IDEAL_SANDWICH.md) allow arbitrary integer
supermodular predictors, including differences of rank functions
after solving just the positive terms.

We minimise with a strict public tie break. Close the comparisons
already made transitively to a partial order P. Its ideals are exactly
the sets that can be cheap prefixes. Structural work is free.

**Theorem.** Suppose we can assign nonnegative integer counts to the
labels. Write h(S) for their sum on S. Assume on **ideals only**

    −a ≤ h(S) − r_M(S) ≤ b.

Then one ordinary basis B of M simultaneously satisfies

    0 ≤ r_M(S) − |B ∩ S| ≤ a+b

on all ideals. We can find B without further comparisons. Hence
[parallel prefix repair](../repair/PREFIX_REPAIR.md) solves M exactly in expected
O((1+a+b)n) additional comparisons on every compatible order. The
algorithm can choose the counts after seeing the transcript.

The relevant quantity is the **range** of the signed error, since
the empty ideal has error zero. Minimising that range over all such
integer counts gives exactly the smallest maximum possible prefix
deficit of any single basis. The reverse inequality uses the indicator
of B as the counts and the full and empty ideals for equality at zero.

This is a simultaneous guarantee. Accuracy just on the actual prefixes
does not supply the construction. Nor do we need a small number of
incorrect membership bits, a small nullity of the proposed set in M,
or a good approximation on arbitrary subsets.

## Move the proposed winners earlier

Regard h as a list of tickets with repetitions. More generally, if

    h(S) ≤ r_M(S) + b

on every ideal, we can assign all but at most b tickets to distinct
independent labels, each weakly preceding the ticket's own label.
Consequently every ideal contains at least h(S)−b assigned labels.
Extend them to a basis and use the other inequality of the theorem.

Here is a proof of this special case of independent representatives.
Remove the first ticket x from the list and call the remaining counts
g. Call an ideal tight if it omits x and g(S) = r_M(S)+b.

* If none is tight, drop the ticket and decrease b by one. The empty
  ideal ensures b was positive. All ideals containing x already have
  a unit of slack for g.
* Otherwise let U be the union of all tight ideals. It too is tight
  by modularity of g, submodularity of rank and feasibility on both
  union and intersection. Adjoining the downset of x to U increases
  rank since it adds at least the ticket x to the original count.
  Choose a weak predecessor y of x increasing rank over U. Assign
  the ticket to y and contract y.

To check the contraction, its new rank at S is r_M(S+y)−1. The only
ideals at risk are tight. Each lies inside U, so y raises rank there
as well. Induct on the remaining list. Contraction guarantees that
the chosen labels are distinct and independent. The drop allowance b
is shared across all ideals.

[Lean](../../LinearMatroid/IdealTickets.lean) proves the simultaneous count
guarantee by this construction from rank axioms, including the choice
of y and the extension to a full basis. The parameters named a,b in
the file are respectively the overcount and undercount allowances.

## Another route for ordinary sets

For 0/1 counts with support H, use the [ideal extension](../exchanges/SWAP_COMPONENTS.md#turning-a-component-into-a-matroid)

    r_J(X) = min over ideals S of (r_M(S) + |X − S|).

This is a matroid with identical greedy decisions on all compatible
orders. It has the exact identity

    |H| − r_J(H) = max over ideals S of (|H ∩ S| − r_M(S)).

So we can discard at most b labels from H to get an independent set
in J, extend there and repair in J. The earlier construction additionally
works in M itself. [Lean](../../LinearMatroid/IdealGap.lean) checks the
extension, identity, greedy equality and deficit bound after extension
of the retained labels.

For example take an ordinal sum of m two-element antichains in the
comparison order. In each pair let one element be a loop and the other
a coloop. Give the loop one ticket. The proposed set has nullity m
in M, yet the signed error stays between −1 and 1 on every ideal.
To make the true answer depend on prices too, interleave m more
two-element antichains, each a separate parallel pair with a ticket
on one member. Each completed block still has exact counts. The
answer can differ on linearly many labels.

## Ignoring small gaps in a relaxation

Take a matroid R with r_M ≤ r_R and compute its greedy answer H.
Include the implied fundamental exchange inequalities in P. Thus
r_R(S) = |H ∩ S| on every ideal. Fix an integer d ≥ 0.

Form the [gap graph](../trees/GAP_COMPONENTS.md) using **only sets with**

    r_R(S) − r_M(S) > d.

As before connect comparable sets. Every ideal in this graph belongs
to the component of H. Indeed S ∩ H has R rank r_R(S) and at most
the M rank of S. From S ∩ H to H the nullity in M cannot decrease,
and both are R-independent. If H is absent from the graph, take H as
the ticket list and finish with expected O((1+d)n) comparisons.

Otherwise one further solver suffices under the following condition.
Choose a matroid N between M and R in rank that satisfies

    r_N(S) ≤ r_M(S)+d

on the component of H. No approximation is required on other deep
components. Solve N and add its exchange inequalities. On every
remaining ideal the count of N winners lies between r_M and r_M+d.
Apply the theorem with that count. This costs one R solve, one N
solve and expected O((1+d)n) additional comparisons. The sandwich
and approximation checks can even be restricted to ideals of the
first transcript. All inequalities are testable by free enumeration.

A convenient sufficient test for N is to keep the true ranks of
just those cyclic flats F satisfying

    |H ∩ F| > r_M(F)+d.

Indeed if S is a deep ideal, take the cyclic core F of its closure.
Then r_M(S) = r_M(F)+|S−F|, so F passes the displayed test. Its
quota forces r_N(S) ≤ r_M(S). For example start with a laminar
relaxation R. If the flats passing this test can be added to its
tree without crossings, solve the enlarged tree. This allows arbitrary
crossings among discarded constraints. The same proof permits an
extra d units of slack on the added quotas. Lean checks the final
count implication and the witness inequality in `hot` and `witness`.

### Why a threshold needs care

Blindly replacing r_M by min(r_R,r_M+1) can fail even for two binary
matroids of rank two. On a,b,c,d let M have loops a,b and basis c,d.
Let R have three parallel classes {a}, {b,c}, {d} with every pair
from different classes a basis. This is a relaxation. The proposed
function has values 1,1,1,2 on ab,bc,b,abc respectively, contradicting
submodularity. The method never assumes such a function is a rank.

### A connected graph that separates at depth one

Take two disjoint blocks A,B of size 2k each, cap each at k and
truncate to rank 2k−1. Add a loop z. Compare this M to uniform R
of the same rank on all labels. Every bad R basis can be joined to
one containing z by a single exchange, retaining a dependent set
because of z. All bases containing z are connected. Thus there is
just one ordinary gap component.

At depth one, every deep set must overfill exactly one block in the
following sense. Write u,v for the two block counts. If both are at
least k−1 then M rank is at least 2k−2. Otherwise a deep set with
v ≤ k−2 must have u ≥ k+1, since z contributes at most one excess.
The other orientation is symmetric. These orientations cannot be
comparable. Both occur for k ≥ 3. For the first orientation, keeping
only the A cap, the loop and the root gives exact ranks on that
whole region. Use the other cap for the second orientation. This
example demonstrates the separation, and the original matroid also
has a direct laminar solver.

## Scope

The rank and ticket arguments do not guarantee an inexpensive N or
bounded signed error on arbitrary matroids. The time for structural
search can be exponential. The expected comparison estimate invokes
the existing set-extrema and prefix-repair analysis. That cost and
the cyclic-flat and component applications are written proofs.
