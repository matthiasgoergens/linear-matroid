# Test many incompatible pairs in one scan

[Credit the other side of a Hall obstruction](SCAN_CREDIT.md)
gives the minimum extra rank for a fixed scan. Six exceptions can
force linear rank in the earlier blocker lists while the revised
cost is zero. Large remaining costs require disjoint paths.

The [route test](DOT_REACH.md) sends matching errors along directed
paths. Here we can allow cycles. For a proposed obstruction to a
matching, each label we want to charge gets two short instructions.

* Put a set L before it, so it loses in the first minor.
* Keep a set F after it, so it wins in the second minor.

We can pay once to remove a shared set C from **all** the L lists.
The price is a marginal rank. A paid label can still be tested.
We can also randomly activate columns, keeping only tests that
cannot interfere. The number of distinct competing columns matters,
even if each has thousands of labels.

## Two certificates per test

Use the [one-sided reduction](TWO_HOP.md). On U = X ⊔ Y, with
n labels on each shore, write

    A = M / I restricted to U,    B = M / J restricted to U,
    R = M restricted to U,        w = r_R(U) − n ≤ t ≤ k.

We put aside t pairs after k exceptions. In A the P basis is X and
the Q basis is Y. In B the Q basis is Y too. Rows contain the
reversed components at X in A and columns those at Y in B. A target
pair x,y shares both parts and has P(x) < P(y), Q(y) < Q(x).

Fix D ⊆ X and S ⊆ Y with no target pair between them. Let K = Y − S.
Move K to the front of P, leaving the rest in order. Let V be the
members of D winning in B. Then

    |D| + |S| − n ≤ |V| + w.

Indeed in A all K win and each y in S still loses since it keeps all
its P predecessors. Thus |S| members of X win. At most w of them
lose in B since both answers lie inside the R answer on this order.

For each x in V do two separate computations.

1. **Loss.** Delete the members of S outside x's row and run Q in A.
   The [zero crossing result](IMPROVING_CUTS.md) at X applies since
   only outsiders were deleted. In this row nothing changed, so x
   loses. Take L(x) to be its fundamental support in the resulting
   basis. Its labels precede x in Q. Its S labels are in x's row.
   Its X labels are outside that row and belong to the X winners of
   the single scan in Q with all S deleted, by restriction.
2. **Win.** Move all Y except the members of S in x's column to
   the front of P and run B. Moving Y forward can only remove
   improving exchanges at Y. The column rule therefore applies,
   and the order in x's column is unchanged from the test defining V
   (keep P order within the moved set). Thus x wins. Take F(x) to
   consist of all outsiders that can replace x in this basis.
   These follow x in P. Its Y labels lie in S in x's column since
   the promoted Y all win.

L(x) spans x in A. In B, U − (F(x) ∪ {x}) does not span x since
every member lies in the closure of the winning basis minus x.
No Y label can belong to both lists. Such a label would give a
target pair. In particular a conflict within a test requires a
second X label z with P(x) < P(z) and Q(z) < Q(x). The opposite
orders need only be checked on actual witnesses.

## The rank charge

Take any C ⊆ U. Test distinct members of V in any order. For each
test x insert L(x) − C and then x into a growing set, starting at K.
Require that up to and including the insertion of its prerequisites
the set contains neither x nor any member of F(x). Then

    number tested ≤ w + r_A(K ∪ C) − r_A(K).                     (1)

**Proof.** For the growing set T use the potential

    r_M(T ∪ I ∪ C) − r_M(T).

It never increases. At the test x the second rank rises since x
wins even after contracting J, by avoidance of F(x). The first
cannot rise since L(x) is present on that side. The initial value
is r_M(I) + r_A(K ∪ C) − r_A(K), since K is independent in both A
and R. At the end the value is at least its value at U, namely
r_M(I) − w. This proves (1). The really relevant charge is the
difference of the two endpoint potentials. One may start with
any larger set avoiding all the forbidden labels and test labels.

Equivalently draw a precedence arc j → i between different tests
if L(i) − C together with i meets F(j) together with j. Put a loop
at i if L(i) − C meets F(i). Any acyclic induced subset can be
tested in topological order. In particular a partition into b such
subsets bounds |V| by b times (1). A directed cycle of any length
at least two takes only two passes. Dense conflicts through one
common label can instead be removed by paying at most one rank.

## Sampling competing columns

Here is a sufficient test without finding a good scan order.
Use increasing P on V. For i in V let H(i) be the set of columns
of j in V with P(i) ≤ P(j) such that

    (L(i) − C) ∩ (F(j) ∪ {j}) ≠ ∅.

The test label i itself cannot obstruct any later j since F(j)
follows j in P. Suppose at most e tests have their own column in
H(i), and all others have |H(i)| ≤ s. Put a = r_A(K ∪ C) − r_A(K).
Then

    |D| + |S| − n ≤ w + e + 4 max(1,s) (w+a).

Indeed activate each column independently with probability
1/(2 max(1,s)). Keep a test when its own column is active and all
columns in H(i) are inactive. Each nonexceptional test survives
with probability at least 1/(4 max(1,s)) by the union bound
conditional on its own activation. Every retained list satisfies
(1), proving the estimate by averaging. At s = 0 take all
nonexceptional tests directly.

One explicit choice of C is all X labels in L(i) later than i in P,
over all i in V. Now every conflict is witnessed by a member y of S
in the row of i and the column of j, with

    P(i) ≤ P(j) < P(y),    Q(y) < Q(i).

Consequently e = 0 and s is at most the largest number of other
columns met by these S witnesses in a single list. In particular
bounded row size suffices for bounded s, with unrestricted column
sizes. It is enough to pay for X witnesses which actually obstruct
a test at or after i. One can trade a smaller C for larger s or e.

If the displayed deficiency bound is at most b for every target-free
rectangle, Hall gives n−b pairs, hence total loss at most t+b.
The tests may be chosen separately for each rectangle. This is a
conditional result. Neither a small rank payment nor a small number
of competing columns is known in general. A bound on the number of
exceptions alone does not bound the number of X order inversions.

## Checks

[Lean](../../LinearMatroid/ConflictScan.lean) checks the rank telescoping,
the shared payment with a free starting set and the deterministic
implication from column activation. The construction of the two
certificates, averaging and the Hall reduction above are written
arguments. Run `python3 -B experiments/two_hop.py`. The
[checker](../../experiments/conflict_scan.py) constructs both bases and
certificates, checks the rank toll and tests column masks for three
choices of S on each of 2,500 seeded binary refits. This is a
structural test for a pair of possible orders, with no claim of an
efficient comparison procedure to prepare those orders.
