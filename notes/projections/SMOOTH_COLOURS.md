# All fixed-size releases for arbitrarily small recursive volume

[Sample-sensitive survivors](../sampling/DEEP_VICTIMS.md) use the paid release theorem in the reversed dual to improve the sufficient two-base retention threshold to 71.1%.

[Contracting local reports](POOL_RELEASE.md) improves the unconditional factor from 5^h to 3^h and gives a smaller fanout for an exact level.

[Hidden changes of rank](LEAF_PROXY.md) allow different exceptions per price interval and charge a shared matrix error once per leaf.

[Adaptive release lists](ACTIVE_RELEASE.md) charge only active rows across all parents and cover unions of any fixed number of overlapping groups.

A single colour split can be made **as cheap as desired in
recursive volume**. Its outputs are exact answers for every child,
so we can split again using fresh randomness. There is no early
stop. This improves the [earlier colour levels](COLOUR_TOWER.md).

## Results

On any n-label matroid with reference basis B of q rows, minimise in
a strict order. Let F(T) be the free winners after contracting B − T,
with all remaining elements competing. Write

    U_h = ⋃_{J ⊆ B, |J| ≤ h} F(J),       G = F(B).

For every fixed integer h ≥ 1 and ε > 0 we can return W with

    U_h ⊆ W ⊆ G

using expected O_{h,ε}(n) comparisons plus ordinary exact matroid
calls of expected total ground size at most εn. These are bounds on
every fixed input. We can include other certified winners. We need
not decide which releases elected each member of W.

Two consequences have different scopes.

* **Unconditional algorithm.** With H = 1 + log* n we can obtain
  such a W in expected O(n 5^h log₂(2H)) comparisons, with no paid
  calls. Thus for each fixed h the overhead beyond linear is only
  logarithmic in H. For h ≤ 2 use the [linear algorithm](TABLE_ROUTE.md).
* **Sufficient condition for linear comparisons.** Suppose on every
  input consisting of two disjoint bases we can choose B and make
  other sound decisions in expected linear comparisons. If, for
  fixed h and δ > 0, the expected size of U_h plus the expected
  number of other distinct decisions is at least δn, then **every
  matroid can be optimised in expected linear comparisons**. This
  extends [the three-row criterion](COLOUR_COUNTS.md) to all fixed h.
  Count only decisions on real labels in padded problems.

The second hypothesis is open. The first assertion gives a fast
exact algorithm when a positive fraction is covered in expectation
on every remaining minor, by contracting the reported winners and
repeating. It also works with another procedure certifying enough
additional decisions. In contrast, the linear reduction uses
auxiliary matroids that need not be minors. Neither assertion
bounds RAM time.

## The one-level experiment

Fix an integer t ≥ 4. Set m = t⁴, p = 1/m and b = tp = 1/t³.
Colour rows independently and uniformly with m colours. Use the
[smoothing lemma](SMOOTH_RELEASE.md) with one shared draw of
j,A,R,D,E, independent of the colouring. The role of T is played
in turn by each entire colour class Tₗ. The rates of the training
draws are the same for every class. Obtain

    F(A),        C = F(A + R + D + E).

Here + denotes union. We want **all** answers F(A + Tₗ).
After contracting F(A) the remaining reference basis is B − A.
Indeed F(A) completes B − A to a basis. For every further release,
F(A) persists by monotonicity. Contracting it preserves the other
decisions, so the answers we need in this residual matroid are

    Yₗ = F(A + Tₗ) − F(A).

These are ordinary basis problems of ranks |Tₗ − A|, summing to
at most q. Each label occurs at most once in each problem.

At each row i outside A take the cheapest replacement zᵢ, allowing
itself, against the residual reference basis. This is one batch of
set minima and gives exactly F(A+i) − F(A). Put

    Lₗ = {zᵢ : i ∈ Tₗ − A} ⊆ Yₗ.

Deduplicate inside each colour. By the smoothing lemma

    E Σₗ |Yₗ − (C ∪ Lₗ)| ≤ m · 10q p²/b = 10q/t.              (1)

The per-colour statement suffices. The m tests are dependent.

### Predict counts on two different sets of keys

For each label x let cₓ count how many Yₗ contain it. We only need
the counts. Given exact totals any feasible tuple of bases with
these totals is optimal since its total weight is the same as
that of the true tuple. Every component optimum is unique under
strict priorities, using order positions as weights. Recover the
tuple by free unweighted search.

Outside C, guess the number of colours listing x in Lₗ. These
guesses never overshoot, so their expected total absolute error is
at most (1). Inside C, buy each Yₗ independently with probability
1/t and guess t times its bought count. These solves have expected
total rank at most q/t. Conditional on the training draws and
colours, the count estimate has mean cₓ and variance (t−1)cₓ.
Clipping to legal multiplicities cannot increase error. Therefore

    E Σ_{x∈C} |guessₓ − cₓ| ≤ √(E|C| · tq) ≤ √6 q/t,

by Cauchy–Schwarz and E|C| ≤ 6bq. In particular the expected
total count error is at most 13q/t. All targets are fixed before
buying the subsample. The possibly large set of singleton reports
outside C is never sent to a solver to learn its order.

### Two ways to pay

For the paid reduction, use [symmetric copies](../repair/COUNT_REPAIR.md)
and [square repair](COLOUR_COUNTS.md#estimating-a-whole-family).
For any batch of at most m problems on at most n common keys and
expected absolute count error e, choose height s least with
2^(2^s) ≥ m². The expected volume of ordinary exact calls is at most

    2n/m + 64 log₂(m) e.                                     (2)

The comparison overhead is O_t(n). Indeed the symmetric matroid
has at most mn copies, and the finite repair tree has O_t(1)
nodes, each with linear expected filter cost in its live size.
The copies are ordered by the real keys with public ties.

Apply (2) first to the two training solves with empty guesses
(expected total rank ≤ 8bq), then to the bought problems with
empty guesses (≤ q/t), finally to the whole family with the above
guesses (≤ 13q/t errors). Thus the **entire level at one node**
costs O_t(n) comparisons and O(n log₂(t)/t) expected ordinary
volume. This tends to zero as a fraction of n. All uses of (2)
can condition on the input of that batch and use fresh randomness.

For the unconditional algorithm use [repeated-key repair](../general/KEY_SEAL.md)
instead. Put P = ⌈H log₂³(2H)⌉. It costs expected O(n + P e)
comparisons, regardless of the number of occurrences, using the
ambient n as an upper bound on the distinct keys. If N nodes at
one depth share the original order, pool each of the three batches
across all nodes. Summing forecasts by key only reduces the total
absolute error by the triangle inequality. Exact totals recover
every separate answer. The three batches cost O(n + PNn/t) in
expectation. All singleton nominations together use at most Nn
sets on n labels, so cost expected O(n log₂(2+N)) by
[shared minima](../../THEORY.md#verification-and-sampling).

## Building the tree

At each node start over in its residual matroid. For child l contract
the known F(A + Tₗ), leaving B − (A + Tₗ) as reference. Here F
and B are local to the parent. Record the winners along the path.
The lifting argument above composes. At depth h−2 finish every node
by the [two-row search](TABLE_ROUTE.md), batched together by the
[shared table](TALL_TABLE.md). For h ≤ 2 just use that search.

To track a witness J, follow the colour of any still required row,
or any child if none is left. Each step releases at least that row
and may release more of J for free. At the leaf at most two remain.
By monotonicity and lifting, every member of F(J) was recorded on
that path or appears in the final search. Conversely every report
wins globally. Return the union.

For fixed h, allocate ε/h volume per depth in units of the original
n. Given the deterministic upper bound N on the number of nodes
there, choose t large enough that the per-node bound above is at
most εn/(hN). The next depth has at most Nt⁴ nodes. All constants
are fixed before seeing any weights. The induction only needs
fresh draws at each node, so a parent chosen by earlier comparisons
causes no conditioning problem.

For the unconditional algorithm take t = 4NP, starting with N = 1.
The per-depth budget including minima is O(n log₂(2+N)). Update
N to Nt⁴. Then log₂ N at depth j is (5^j−1)log₂(4P), counting
the root as depth zero. The last table costs O(n log₂(2+N))
too. Summing the geometric bound proves the unconditional result
with an absolute constant, even if h varies. One can always cap
the work by running the general algorithm in parallel.

## Closing the linear reduction

Apply the [two-basis reduction](PARTIAL_STEP.md) to the current
problem. Its padded instance size n′ is between half and twice the
current size. Genuine winners there settle distinct original labels
in the chosen polarity. Run the hypothesised preparation and the
paid procedure on the same instance. Allowing overlap, the expected
number settled is at least δn′/2. Choose ε = δ/4. The expected
ordinary volume is then at most half the expected number settled.
The expected overhead is also bounded by a constant per expected
decision. Repeat in the remaining minor.

As in [colour counts](COLOUR_COUNTS.md#closing-the-conditional-recursion),
first provisionally answer exact requests by an oracle. Total
expected requested size in a pass is at most half its starting
size. Recursively implement requests with fresh randomness. Summing
by generation gives expected linear comparisons and almost sure
termination. Individual children need not shrink. This argument
requires the hypothesis for all two-base instances reached by this
reduction, including those from the symmetric-copy calls.

## Proof status

Lean also checks [coverage along the tree](../../LinearMatroid/SmoothRelease.lean)
using cumulative release masks. The [sampling proof and exact checks](SMOOTH_RELEASE.md#checks)
and [colour count arithmetic](../../LinearMatroid/ColourCounts.lean)
cover parts of this argument in Lean. The complete algorithm,
conditional expectation accounting and recursive complexity
bounds are written proofs. The constants for the paid reduction
grow very quickly. The conclusion concerns comparisons alone.
