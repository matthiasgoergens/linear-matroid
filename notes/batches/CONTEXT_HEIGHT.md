# Prepaying a few demands to merge pilot choices

In [the deletion span algorithm](DELETION_SPAN.md), a context is a
set of pilot demands already paid for. One awkward family has m
resources and m contexts, each missing a different resource. To
tell which contexts absorb a block for free we may need m successive
discoveries. **Prepay one extra resource per solution** and all
contexts become identical. This costs one across all blocks together.

Here is a general bound with that tradeoff. It charges the overlap
between alternatives, allows arbitrarily many branches at a node,
and comes with an exact obstruction for independent binary choices.

## What the algorithm can prepay

Fix a normalised monotone integer submodular cost f on comparison
cells. Write f(X | A) = f(A ∪ X) − f(A). Run the first call of the
deletion span algorithm. Each context has a known set P of reported
true cells spanning the selected pilot demands. Use the whole
context for every block. Using more selected pilots in a block can
only decrease its marginal costs.

Choose, for each P, a superset Q of P from the known true cells,
with f(Q) ≤ f(P)+e. We can for example take unions of pilot reports.
We keep the original choice of groups and its benefits. The extra
cells are charges only. All choices of Q may be made by free search
before the second call.

In block B, use the conditional costs

    X ↦ min(t_B, f(X | Q))

in the second call. If the actual demands U of a proposed piece
satisfied f(U | P) < t_B, they still qualify. The returned report
for this piece spans U in the presence of Q. Replacement in any
extension gives the same conclusion for the union V of all chosen
pieces. Hence the computed bill obeys

    f(P ∪ V) ≤ f(Q ∪ V) ≤ f(P ∪ V) + e.

The last inequality is diminishing returns. Maximising benefit less
the computed bill loses at most e against any original benchmark.
For [slot merging](ROW_ANCHOR.md#recovering-actual-purchases) the
largest optimal right set for the padded report covers all required
leaves, including any unreported ones. We may discard extra rows
and buy extra slots within the bill. For general f one gets an
upper bound and a spanning report for the enlarged demand set.

## A bound using the last witness

Fix one block, write t = t_B ≥ 1, and consider the padded contexts.
The joint height is the largest number of active cells we can list
so that at every step, for some context Q, the prefix X so far has
f(X | Q) < t and the next cell increases f(X | Q). The witness Q
may change at every step.

For each possible **last witness Z**, choose a list of sets A with
integer budgets c_A. For each Q, including Z, there must be an A
in the list contained in Q with either

    c_A ≥ t + f(Q | A)                                      (1)
    c_A ≥ 2t−1 + f(Z | A) − f(Z | Q).                      (2)

Then the height is at most the maximum over Z of the sum of its
budgets. The lists are only for analysis. The algorithm can compute
the best such bound without knowing the active cells of the block.
In particular different last witnesses need not share a list.

**Proof.** Choose the list for the actual last witness. Throughout
the sequence, before each addition, f(X | Z) < t by monotonicity.
Use potential

    Σ_A min(c_A, f(X | A)).

When Q witnesses a step, its assigned A also sees a positive
increment by diminishing returns. Under (1) the term is below its
cap since f(X | A) ≤ f(Q | A) + f(X | Q). Under (2) use

    f(X | A) ≤ f(X | Q) + f(X | Z) + f(Z | A) − f(Z | Q).

Indeed f(X | A) − f(X | Q) equals f(Q | A) − f(Q | A ∪ X).
This difference can only increase on adjoining Z to X. Expanding
the resulting difference at Z bounds it by
f(Z | A) − f(Z | Q) + f(X | Z), as required. Both prefix costs
are at most t−1. Thus some term rises by at least one and no term
decreases. This proves the bound.

The same proof allows fractional assignment. Give each budget a
nonnegative multiplier, requiring a total multiplier of at least
one among the budgets that can pay for each Q. Multiply the
potential and the bill termwise.

## Many branches and long chains

Suppose contexts are leaves of a public tree, with an anchor A at
each internal node contained in every context below it. Suppose
two leaves Q,Z splitting at that node have

    f(Z | A) − f(Z | Q) ≤ λ_A.

For a fixed final leaf Z, pay t for Z itself by (1). One budget
of 2t−1+λ_A per ancestor pays by (2) for **every** leaf diverging
there. The height is at most

    t + max over paths of Σ_A (2t−1+λ_A).

With coverage costs the difference counts shared resources beyond
the anchor. The bound also works for nonrepresentable matroid rank.
For one common anchor and disjoint extra resources in each branch,
height is at most 3t−1 independently of the number of branches.

Long chains need not cost their full length. Suppose the contexts
after one common anchor split into arbitrarily many inclusion
chains, with overlap at most λ across chains and cost above the
anchor at most R. Within each chain group the contexts by the
integer quotient of that cost by e+1. Round each up to the largest
context in its group. This spends at most e. For any last context
there are at most 1+floor(R/(e+1)) representatives on its own
chain, each costing t by (1). One budget handles all other chains.
Thus height is at most

    t (1+floor(R/(e+1))) + 2t−1+λ.

Return to the two calls. With first-call budget D, block omission
parameters a_B and height bounds b_B, expected comparisons are
O(n log₂(2+(D+Σ_B a_B b_B)/n)). For adaptive padding use a uniform
bound or take expectations of the second budget and apply concavity.
In particular with D and Σ_B a_B t_B linear, R = O(n), λ = O(1)
and e a sufficiently small fixed fraction of n, the chain example
costs expected linear comparisons. A positive linear score after
the charge at penalty 96 would suffice in the [noisy reduction](../certificates/NOISY.md)
if such preparations exist on every two-basis input.

## Independent choices resist padding

Take m pairs of resources. Each context chooses one resource from
each pair, independently, so all 2^m contexts occur. The cost is
the number of resources. All resources are active in the block.
Take t = 1. For each context allow **any** padding by at most e
more resources. For integers 0 ≤ e < m the smallest possible joint
height is exactly

    m−e+1.

For e ≥ m it is zero. These resource sets can be implemented with
one active comparison cell per resource.

For the lower bound choose a uniform binary string p. At coordinate
i the context obtained by flipping i is also uniform. Thus the
expected number of coordinates where this flipped context has
padded the resource chosen by p at i is at most e, by summing
the individual probabilities. Fix p with at most e such coordinates.
List its chosen resource at every other coordinate. Each step is
witnessed by the context flipping just that coordinate, which contains
all preceding choices and still misses the new one. Finally append
any resource missing from the padded p. This last step is witnessed
by p itself, and at least one resource is missing since e < m.

For the upper bound fill both options in the first e pairs for
every context. Only m−e pairs can give steps. Once both resources
of any pair have been listed no context contains the prefix, so
only the final step can repeat a pair. This proves equality.

This lower bound concerns the joint height of these padded
conditional closures. It does not rule out choosing one good
context cheaply or using a different closure. In particular the
resource choices in this example have no hidden optimisation
difficulty when all activations are given.

## Verification

[Lean](../../LinearMatroid/ContextHeight.lean) proves the overlap inequality,
the potential increase and the integer height theorem for arbitrary
lists of anchors. It also proves the coordinate-flip averaging step
of the lower bound. The algorithmic reduction, fractional extension
and combinatorial constructions above are written proofs.
[The checker](../../scripts/check_context_height.py) enumerates 65,880 padding
strategies on the small cubes and checks the missing-one example
through ten resources.
