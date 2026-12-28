# Many tight cuts from local scores

[One auxiliary matroid](PARALLEL_SPLIT.md) gives a tight cut if
it passes a test on parallel pairs. We can generate many cuts at
once without requiring the answers to come from a matroid. There
is an exact local test, a least correction of any proposed rule
and a way to pay for exceptional labels just once across all cuts.

Minimise on M in a strict weight order. For each x write Pₓ for
the labels cheaper than x. Give x a public integer rule fₓ(S) on
possible predecessor sets. Require only that adding predecessors
cannot increase the score. The rules for different labels need
not be increments of a common function.

## The test

Whenever distinct b,x are parallel nonloops after contracting S,
require

    f_b(S) ≥ fₓ(S+b).                                         (1)

Test both orientations. Give x its actual score fₓ(Pₓ). A class is
the set of labels with a particular score. Visit classes from high
to low. Solve each class in the original matroid after contracting
all earlier classes and deleting all later classes.

**Theorem.** Condition (1) is necessary and sufficient for the
result to be the true optimum on every order. Equivalently every
upper level set of the scores is tight at the true greedy basis G.
The class solves are independent once the scores are available.

**Proof.** For any feasible exchange b → x at G, b is cheaper than
x. There is a parallel witness S with

    P_b ⊆ S,     S+b ⊆ Pₓ.                                    (2)

Take P_b together with the other basis members of the fundamental
circuit of x. All these labels are spanned by G−b, since even the
rejections before b are spanned by winners before b. Thus neither
b nor x is spanned. Together they add just one rank by the circuit.
Now

    f_b(P_b) ≥ f_b(S) ≥ fₓ(S+b) ≥ fₓ(Pₓ).

Hence every exchange keeps its direction when we sort by score,
retaining true order within ties. Greedy still gives G since each
outsider is spanned by its earlier fundamental neighbours. This
stable order is exactly the class algorithm. Its class prefixes are
tight. Conversely, if (1) fails put S first, then b then x. Greedy
takes b and rejects x, and reversing just these two changes that
decision and leaves the remaining decisions unchanged. So x can
replace b, yet an upper level set includes x and omits b. Such a
set cannot be tight.

## Charge the union of mistakes

On the actual order draw b → x whenever (1) fails at some witness
satisfying (2). Keep only edges with the actual score of x strictly
higher than that of b. For the class answer H,

    |G − H| ≤ maximum matching size in this graph.

Indeed use [feasible inversion matching](../exchanges/EXCHANGE_PACKING.md) from
G−H to H−G. Each pair is an exchange at G reversed by the stable
sort. Its witness above violates (1). Even restricting the graph
to these two shores is sufficient.

In particular we can use a public upper bound by keeping all square
failures with the indicated actual score inequality, without (2).
A vertex cover of size d costs at most d missed winners across
**all** levels, however many thresholds each edge crosses. We may
also use a vector of rules ordered lexicographically. In that case
the same proof charges only failures in the first coordinate that
distinguishes the actual endpoints, using its scalar witness.
This differs from [adding slacks](../cuts/ZERO_FIRST.md). For two parallel
labels scored 0 and k in cheap-first order, the k intervening integer
thresholds each cost one slack but a single vertex covers the error.

For example, with scores obtained in expected O(n) comparisons,
classes of size at most a and an expected d misses, exact optimisation
takes expected

    O(n log₂(2+a) + d L log₂(2L)),    L = (1+log* n) log₂²(2+log* n),

by sorting within classes and [repair](../general/KEY_SEAL.md). No minor
hypothesis is needed. Use any cheaper class solvers in place of
sorting. For a prediction on every minor, a sufficiently small
constant fraction of misses already suffices by [fresh repair](../repair/PREDICT.md).

## The least safe enlargement takes one step

Given decreasing proposals g, form

    f_b(A) = max(g_b(A), max gₓ(S+b)),

where the inner maximum ranges over S containing A and x parallel
to b over S. Omit an empty maximum. Every decreasing solution of
(1) above g must dominate this expression. The expression decreases
with A. To check (1), observe that x is a loop after contracting
S+b, so **its** score there cannot be raised by the formula. No
second round of propagation is needed. Applying this to each Boolean
threshold gives the same completion.

For static proposals gₓ = cₓ, at the moment b arrives this is just

    maximum cₓ in the component of b in M/P_b.

Indeed two different labels share a circuit in that contraction
exactly when they can be made parallel nonloops by further contraction.
For one direction contract the rest of the circuit. For the other,
lift a circuit of the further contraction. Isolated labels include
themselves.

**Reporting the least scores can require Ω(n log n) comparisons.**
Take the uniform matroid of rank 2m on 4m labels. Give m sentinels
distinct static scores m,m−1,…,1 and everyone else zero. In the
first 2m positions put the sentinels in that order with m named
clients interleaved. Each client independently chooses one sentinel
and goes immediately before it, using public ID order inside a group.
The remaining 2m labels come last in a fixed order. At each client
the contraction is uniform of positive rank strictly below its size,
so the entire remainder is connected. The completed score names
exactly the chosen sentinel. Hence there are m^m different required
outputs, even though the optimum basis is constant on these orders.
Decision-tree leaf counting gives the bound, also in worst-input
expectation for zero-error randomisation by averaging over uniform
assignments. Sorting gives the matching upper bound. This is a
lower bound for the least completion, not for finding some valid
majorant or for optimisation.

## Compile rules from affordable observations

Suppose each x can observe a state uₓ(S) at its arrival. Use one
vertex per (label, state). Draw arcs from

* (x,uₓ(A)) to (x,uₓ(B)) whenever A ⊆ B,
* (b,u_b(S)) to (x,uₓ(S+b)) on every parallel square.

A valid score depending only on the observed state must decrease
weakly along every arc. Conversely these inequalities suffice.
Assign distinct descending integers to the strongly connected
components in topological order. This is the **finest** valid
scoring of these states, since vertices in a common component are
forced equal. Only the vertices actually visited on this input
contribute labels to a class. One may drop the second type of arc
at exceptional endpoints and use the matching bound. The graph is
public and may be exponentially large.

For a concrete comparison budget let each label observe any number
of tests of the forms

    Is x cheaper than every member of T?
    Is x cheaper than at least one member of T?

Allow O(n) tests overall with arbitrary overlaps. Batched [set
extrema](../../THEORY.md#verification-and-sampling) and one comparison
per test cost expected O(n) on every input. Empty sets are free.
The state may be the complete vector of results. A row of many
tests can share its budget with rows requiring none.

There is also a way to share a single test across many labels.
Specify O(n) public subsets Uᵢ, each with an arbitrary union Cᵢ
of components of M restricted to Uᵢ. Include x in a mask when,
for some i with x in Cᵢ, it precedes every label outside Uᵢ.
For a single i the rule passes (1). If x qualifies after S+b,
the whole square lies in Uᵢ and b and x must be in the same
component there. So b qualifies too. Disjunction preserves (1).
Compute the minimum outside each Uᵢ and then, for each x, the
maximum of the minima addressed to x. Use infinity for an empty
complement and omit labels with no address. Two batches of extrema
and n comparisons suffice even with quadratic incidence.

For instance let p,q be parallel and let a third label z be a
coloop. Give p and q score one precisely when cheaper than z,
and z constant score zero. This passes the test. The number of
ones can be zero, one or two, so the scores cannot be greedy
increments of any one fixed set function. The construction extends
to connected inputs by taking components inside restrictions.

What is missing is a choice of cheap observations on arbitrary
matroids that keeps the occupied classes small or easy to solve.
One can always take the true greedy bit as the observation, but
evaluating that observation is the original problem.

## Verification

[Lean](../../LinearMatroid/ParallelScores.lean) proves the intermediate
parallel witness from rank axioms, the local-to-global inequality,
equality of all greedy decisions after stable sorting, and least
completion for Boolean thresholds. The quantitative bound, compiler
and comparison costs are written arguments.
[Finite tests](../../scripts/check_parallel_scores.py) check all singleton static
proposals on all 68 labelled four-element matroids and 52,224
order tests of random decreasing rules, completion and matching.
