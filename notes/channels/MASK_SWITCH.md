# Switching whole blocks between bases

[Donor erasure](DONOR.md) removes the block-size factor from (4)
and preserves every label's original inclusion probability.

In the [sharp mask argument](SHARP_MASK.md) we chose a single density
band and rounded the marginal scores on a grid. Here is a statement
that works simultaneously at **all** densities. It handles arbitrary
input bases. No score rounding is needed.

Use the components D of the mask disagreement graph at threshold
0 < t ≤ 1 and the same public reveal order. Let e_D be the Bayes
error for the representative after the entire preceding history.
Write q_D for the probability of a mixed component. Give every label
in D the same price

    a_D = max(0, e_D − q_D) / |D|.

Write f(B) = E_A [r(A) − |B ∩ A|] for any fixed basis B. For random
bases use a fresh independent mask in f. Write dist for weighted
symmetric difference at prices a_D.

**Switch theorem.** Given bases B,C and any union R of components,
form two target sets by swapping the memberships on R. There are
two bases P,Q that preserve every label's total multiplicity and obey

    dist(P, B_R ∪ C_out) + dist(Q, C_R ∪ B_out)
        ≤ 48 (f(B)+f(C)) / t,                                (1)

where out denotes the complement of R. This even holds if R is
chosen after seeing both bases. The two target sets can have different
sizes. We can force P to contain B_R and to be contained in C outside R.

For θ = H(A)/m and the choice of t in the sharp mask argument, the
total price is at least 3tm, since ∑ e_D ≥ 4tm and ∑ q_D ≤ tm.
Thus for two independent draws of the true optimum the expected
fraction of price changed is O(s/(mt²)), where s is its expected f.
The same statement holds for dependent draws with the same marginals.

## Count differences pay for membership differences

First, any bases U,V satisfy

    ∑ a_D | |U ∩ D| − |V ∩ D| | ≤ 24 (f(U)+f(V)) / t.          (2)

Apply the [mixed forecast](SHARP_MASK.md#3-reveal-mixed-components-exactly)
directly in M with u a uniform interpolation of U and V. At fixed
interpolation parameter z the resampling and forecast give

    ∑_{D in J(z)} |D| a_D ≤ 8(1+2/t) ((1−z) f(U) + z f(V)).

Indeed a mistaken prediction on a pure block costs at least 1/8
and has probability at least max(0,e_D−q_D). Here J(z) consists of
all components whose interpolated count is at distance at least 1/4
from the integers. Each differing count enters J half the time.
Integrate, then use the trivial bound |D| on the count difference.

Apply multiple symmetric exchange to move all of (B−C) ∩ R from B
into C. Call the resulting version of C the basis P and the other Q.
For completeness contract the common part and restrict to the two
disjoint bases of size d. Put X = B ∩ R. Partition C into independent
sets in M/X and M/(B−X), respectively. Matroid union applies since
on every S ⊆ C their rank sum is

    r(S ∪ X) + r(S ∪ (B−X)) − d ≥ r(S) = |S|

by submodularity. The two ranks sum to d on C, so both parts
saturate. Adjoin the contracted portions to each and restore the
common labels.

On R, P contains B_R, and Q is contained in C_R. Outside R, P is
contained in C and Q contains B_out. The two errors in a component
are equal. Writing b,c,p,q for the four counts, the sum of these errors is
either 2|p−b| or 2|p−c|. Since p+q=b+c, both are at most

    |p−q| + |b−c|.

Apply (2) just twice, to (P,Q) and (B,C). Multiplicity conservation
gives f(P)+f(Q)=f(B)+f(C), proving (1).

## Independent permutations for each block

Take k = 2^h bases. For each component choose **any permutation**
of the k rows, moving its entire subset from each row to the
specified destination. We can repair the resulting k rows into bases
while preserving every column total, at total distance at most

    48 max(0,2h−1) ∑ᵢ f(Bᵢ) / t.                              (3)

Use the same fixed network of pairwise switches for every component.
For k=2 one layer suffices. Otherwise pair the inputs and outputs.
For one permutation draw the bipartite multigraph from input pairs
to output pairs, with one edge per routed row. Every vertex has
degree two. Alternate colours on each even cycle. The first layer
routes one row per pair into each of two half-sized networks, which
now each have a permutation to realise. The last layer puts the two
arrivals into their desired slots. This gives depth 2h−1.

In each switch R is the union of components requesting a swap.
Run (1) on the actual bases arriving there. The ideal permutation
of the current rows preserves distance to the correspondingly
permuted target rows. The triangle inequality adds at most the
switch cost. The sum of f is invariant from layer to layer, proving
(3). In particular this gives a coupling with bounded average error
for independently shuffling the empirical distribution of each block.

## A product sample from the actual prior

Here is a quantitative consequence that does not depend on the number
of components. Fix any collection of components of size at most d.
Let Z take its subset on each of them independently from the actual
law of G on that component. Measure distance only on this collection
and write W for its total price. For 0 < ε < 1 we have

    E min_{basis B} dist(Z,B)
        ≤ ε W + O((d + log₂(1/ε)) s/t).                         (4)

In particular this uses the **given** basis law. The independent
block result in [slack graph](../rivals/SLACK_GRAPH.md) uses a specially
calibrated basis law and gives an unweighted rank guarantee.

Draw k independent rows from the prior, with k the next power of two
at least 2^d / ε². Apply independent uniform row permutations to each
chosen component, leaving the other components unchanged. Pick a
uniform output row. Conditional on the original table and the row
index its target subsets have independent empirical laws. By (3)
its mean distance to a basis is at most 48(2h−1)s/t because the
mean input slack is s.

For each component couple that empirical draw to a draw from its
true law, independently conditional on the table and row index.
The latter draws remain independent after removing the conditioning
since their laws do not depend on the table or row. For an outcome
of probability p the mean absolute empirical frequency error is at
most √(p/k) by the binomial variance. Summing by Cauchy–Schwarz
gives expected total variation at most √(2^d/k)/2 ≤ ε. Each mismatch
costs at most the whole price of that component. Summing gives (4).

## What this does and does not solve

These are structural bounds on the family of possible outputs. They
use only rank computations once the input bases have been supplied.
If the input is a sample from a known prior, we can generate those
bases for free without consulting the real weights. The missing step
is predicting **which** subset a real block should take from its
internal comparisons. Even a feasible recombination need not be
optimal. In particular (3) alone does not justify replacing the
actual joint law with a product when computing the optimum.

[Lean](../../LinearMatroid/MaskEntropy.lean) checks the count inequality
used to charge the two errors and the layer recurrence. The rank,
forecast integration and permutation routing arguments are written
proofs. [Small tests](../../scripts/check_mask_switch.py) enumerate all possible
transfers for random switches on binary and Vámos matroids.
