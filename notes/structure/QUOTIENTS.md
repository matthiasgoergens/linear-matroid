# From open heaps to matroid quotients

[Queries between two bases](../boundaries/GAP_QUERIES.md) characterise fixed
comparisons for an intermediate set and reduce both endpoints to
disjoint problems whose ranks sum to the gap.

**Update.** [Two heaps with transfers](../heaps/TWO_HEAPS.md) resolves the
path and representative questions in Section 3 and gives a
deterministic linear comparison bound for the class G.

[The paper, Section 8](../../paper/structure.tex) gives the structural theorem
and the reduction below. [MELD.md](../heaps/MELD.md) records the two closure
counterexamples and the correction to the earlier twelve-element example.
This note separates what transfers to arbitrary matroids from the parts
of the linear algorithm that still depend on a tree of quotas.

## 1. A reusable reduction

Write Q ≤ L for the quotient relation on the same ground set. Thus
r_L(X) − r_Q(X) increases weakly under inclusion. The difference
g = r(L) − r(Q) is the number of live items. Use a single strict order
throughout, breaking ties by label. Let G(M) be the decreasing greedy
basis of M. No sorting is presumed in the algorithm. We use the sorted
order to describe the answer.

For each prefix P, |G(M) ∩ P| = r_M(P). The quotient inequality makes
each increment of Q an increment of L. Thus G(Q) is contained in G(L),
and the increments belonging only to L occur at the live items. The
[Higgs lift](https://arxiv.org/pdf/1807.01375#page=4) of index i has
prefix rank

$$
\min(r_Q(P)+i,r_L(P))=r_Q(P)+\min(i,r_L(P)-r_Q(P)).
$$

Taking consecutive differences proves the following recipe.

* Commit G(Q).
* Discard everything outside G(L).
* Select the i heaviest members of G(L) minus G(Q).

The first two sets are determined without knowing i. The third step
is ordinary selection. Reporting all the nested optimal bases explicitly
would reveal the entire sorted order of the live items. Even a pair
consisting of the rank-zero and free matroids has this issue.

**Composition.** Give each leaf block j its own quotient pair and
a procedure taking c_j queries for both greedy bases. Above the blocks,
allow disjoint melds and interval restrictions. Compile the residual
problem using the rank endpoints, with just the g_j live items inserted
at each leaf. A target interval [a,b] inside [l,u] removes u−b minima
and a−l maxima. Repeating the recipe proves correctness at every node.
For a prescribed final size the total is at most

$$
\sum_j c_j + 35\sum_j g_j.
$$

For all three output sets use 70 in place of 35. Endpoint procedures
must agree on the tie breaker. With ties, independent choices of arbitrary
optimal endpoint bases need not be nested. For randomised exact procedures
with worst-input expected query bounds, linearity of expectation suffices
for the same expected bound.

**Example outside the original class.** Give one block the upper
matroid dual to the rank-two matroid with parallel classes 0, 12, 34.
Its lower endpoint has rank zero. Meld with a fresh label 5 and ask
for three. This permits every triple except 012 and 034. The crossing
proof in [MELD.md](../heaps/MELD.md) rules out every ordinary interval quota
tree on these labels. Nevertheless the block reduction works. Taking
disjoint copies gives unbounded examples, since the original class is
minor-closed. This distinguishes the reduction from just finding a
different quota presentation.

**A larger application.** Replace projects by disjoint graphs. Select
a forest in each, with bounds on total numbers of chosen edges in
hierarchical groups of projects. Use the rank-zero lower endpoint
and the graphic upper endpoint. Compute a maximum spanning forest per
graph and use only its edges in the quota solver. Every solution is
dominated at its own allocation of sizes by prefixes of these forests.
The exact extra comparison cost is at most 35 times the sum of graphic
ranks. This is a reduction conditional on the cost of the forest routines.
No deterministic linear-time MST algorithm is being asserted here.

## 2. What is gained and what is still missing

A small rank gap need not mean a cheap subproblem. The pair (M,M)
has gap zero. Even insisting on gap one fails, since adjoining a
disjoint (loop, coloop) dummy to that pair still forces the solution
of M. Nor does an efficient disjoint composition explain how to split
an arbitrary M. A split into restrictions can lose the dependencies
across the cut.

There is a canonical pair on either side A of a partition E = A ⊔ B.
Take Q = M/B and L = M restricted to A. For X contained in A, the
rank difference is r(X)+r(B)−r(X ∪ B), monotone by submodularity.
Its final value is the connectivity λ(A). In a common priority order,

$$
 G(M/B)\ \subseteq\ G(M)\cap A\ \subseteq\ G(M|A).
$$

For each label in A, testing independence against earlier A-labels
is the weakest of the three tests. Including all of B is the strongest.
This proves the inclusions by diminishing returns. On the two sides
together only 2λ(A) labels remain undecided. Contract the forced
winners and delete the forced losers. This recovers the idea of
[MINORS.md](MINORS.md) in the language of open heaps.

**Why an ordinary meld is insufficient.** Let A = {a,b}, B = {c,d}
and let the only parallel pairs be {a,c} and {b,d} in a rank-two
partition matroid. On both sides the lower endpoint has rank zero
and the upper endpoint is free. Melding the pairs and choosing two
would allow {a,c}, which is dependent. Changing the pairing across
the cut leaves all endpoint data unchanged. The missing information
is how the two sets of live items interact. The residual minor retains
it exactly.

There is a second cost even at a cheap cut. Computing both endpoints
by independent recursive calls on both sides spends twice the input
volume before processing the residual. Calling a small-gap lemma at
each level does not fix this. A useful decomposition must control both
the comparison costs of the endpoints and those of the residuals.

[The follow-up](../boundaries/BOUNDARY.md) computes both endpoints in one traversal
by passing ordered live sets. It also proves a limitation of that
interface even for graphs.

## 3. A concrete next problem using two heaps

Consider the class G generated by direct sums, truncation and dual
truncation from singletons. It is incomparable with the interval
quota class. Nevertheless it has the following elementary evaluation
problem. Maintain two sets W and D of winners and losers.

* A coloop starts in W and a loop in D.
* A disjoint sum melds like sets.
* A rank decrease by p moves the p lightest winners to D.
* A rank increase by q by dual truncation moves the q heaviest losers
  to W.

Only the final partition is reported. To prove the rules, observe that
truncation retains the leading part of the greedy basis. Apply this
fact in the reversed dual order to get the opposite move. Conversely
every legal tree of these instructions describes exactly such a matroid
expression. With arbitrary empty requests, clip counts to the source
set size first.

There is a useful scalar recurrence. Fix any high-priority prefix X.
Let t count all labels of X currently present and x count those in W.
A decrease leaving k winners gives x' = min(x,k). An increase by q
gives x' = min(x+q,t). Meld adds both coordinates. These equations
are exact for every prefix and determine the entire partition by
successive differences.

**One easy simplification.** Along a path with no new arrivals or
melds, t stays fixed. An arbitrary string of moves has the form

$$
 x' = \min(x+d,\ t,\ c)
$$

for constants d,c independent of X. Start with d = 0 and c equal to
the ground size. A decrease sets c to min(c,k). An increase adds q
to d and c. The formula follows by substitution, using t+q ≥ t.
This summary takes one pass even when a label changes sides repeatedly.
It does not by itself give a compression theorem for a path with
side arrivals.

**Questions to attack next.**

1. Can a path with a bounded number of side labels and arbitrary
   incoming W,D be replaced by a constant number of sorted batches?
   The constant should be independent of the local block size.
   Test equality at every threshold and every feasible pair of
   incoming counts, not just the two all-high and all-low runs.
2. Can a representative certify final membership after moving both
   ways? The earlier proof used the permanence of a rejection.
   An example defeating that proof alone would not give a comparison
   lower bound.
3. For arbitrary cuts, which descriptions of the residual minor cost
   little enough to support a joint endpoint algorithm? Start with
   bounded connectivity, using the matching example to check that
   a proposed description actually preserves the coupling.
4. Can a linear algorithm for a larger class be proved by charging
   comparisons to newly resolved labels or to a potential that decreases
   across all recursive calls? The benchmark is the simultaneous
   sorting and rounding inequality in [Section 5](../../paper/accounting.tex).

## Verification and status

[QuotaFrontier.lean](../../LinearMatroid/QuotaFrontier.lean) proves the
prefix identity and the exact greedy-step rule assuming the abstract
rank-sequence inequalities. [QuotaLift.lean](../../LinearMatroid/QuotaLift.lean)
proves the quotient and interpolation results for the actual quota
trees. The substitution theorem, cut interpretation and two-heap
reduction above are mathematical proofs. The four questions are open
in this project. No priority claim or unrestricted linear bound follows.
