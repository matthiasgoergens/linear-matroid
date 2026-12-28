# Minimum-basis comparison lower bounds for binary matroids

These are research arguments, including a proposed extension of the
hidden-partition method. They have not been formally verified or checked
for priority. All logarithms in counting estimates are base two.

**Claim.** For all sufficiently large even n there is a *fixed* known
binary matroid M of rank n/2 on n elements, partitionable into two bases,
with both lower bounds below for finding the minimum basis.

| Model | Comparisons required |
| --- | --- |
| Deterministic worst case | 2n − O(log² n) |
| Zero-error randomised, worst-case expected | 3n/2 − O(√n log n) |

The same instances can satisfy the [small-restriction obstruction](COVERS.md)
and admit [expected linear optimisation](../heaps/UPPER.md). These are genuine
weight-comparison lower bounds, independent of any restriction on the
algorithm's internal strategy. They say nothing superlinear. For odd n
one can adjoin a loop of fixed extreme weight, simulating comparisons to
it for free, dropping the two-bases promise.

**Source and distinction.** [Reza Bosagh Zadeh, *Lowerbound for Minimum
Spanning Tree*, v2, §5, Proposition 7](https://arxiv.org/pdf/2611.40522v2#page=20)
uses many hidden deficient halves, internal branching and limited ambiguity
to obtain a near-2n deterministic bound for a rational representation.
His Theorem 1 already gives a 1.641n deterministic lower bound on graphic
and hence binary matroids. The rational construction does not directly
give the binary claim. Below we allow a logarithmic rank defect in place
of defect one. The randomised argument uses an additional sign experiment.
Counting deterministic decision-tree leaves by itself would not prove it.

## 1. What a good half buys

Write n = 2r and k = ⌈3 log₂ r⌉. Call an r-subset H good if

1. r_M(H) = r−k,
2. the restriction M|H is connected, and
3. the contraction M/H on the complement is connected.

We will construct one M with a family G of at least 2^{n−O(log² n)}
good halves. Write K = n − log₂ |G|. Give H all the lower weights
and its complement all the upper ones. Call a comparison internal if
both endpoints are on the same side, crossing otherwise.

**On every such input at least n−2 comparisons are internal.** Even
given H, one must separately solve M|H and M/H, by the greedy split.
A crossing comparison has a fixed answer. The internal comparison graph
on each side must connect that side, by the [component argument](../../THEORY.md).
Indeed any alternative internal order compatible with the comparisons
can be combined with the unchanged other side and preserves the transcript.
This reasoning applies to an algorithm that was never told H.

**The output almost specifies H.** Every output basis B has r−k items
in H. Thus B is compatible with at most

    L = binom(r,k)^2 = 2^{O(log² n)}

good halves. This is a uniform bound, regardless of the internal orders.

## 2. Deterministic leaf count

Fix H and restrict the decision tree to all orders within the two sides.
Suppress unary nodes. On each path at least n−2 comparisons branch:
each first comparison joining different components of the undirected
comparison graph on a side can be answered either way. There are no
previous constraints between those components under the fixed split.
Each restricted tree has at least 2^{n−2} leaves. Each original leaf
can serve at most L halves by the output bound. Hence its maximum depth
is at least

    n − 2 + log₂ |G| − log₂ L = 2n − 2 − K − log₂ L.

## 3. Zero-error randomised lower bound

We give one distribution for the fixed M that works against every
deterministic correct algorithm. Choose H uniformly from G. Label the
elements once and for all 1 through n. Give item i weight

    −(n+1−i) if i ∈ H,    +(n+1−i) otherwise.

Thus H is exactly the light half. Crucially, for i < j a comparison of
i and j reveals **only the bit of i**. Its magnitude is larger, so its
sign determines the outcome. Whether this comparison is crossing depends
on *both* signs.

Let T count the comparisons that reveal a bit for the first time, and
X the crossing ones among these T. The full path has at least n−2 + X
comparisons by §1. We show E[X] ≥ n/2 − O(√n log n).

### Almost all bits must be read

The algorithm on these orders can be simulated by a binary tree asking
only previously unread bits. All other answers follow from bits already
read. There are at most 2^t leaves at depths ≤ t, and each accounts for
at most L good inputs. Thus for t = ⌊n − K − log₂ L − 2 log₂ n⌋ the
probability that T ≤ t is at most 1/n². In particular

    E[T] ≥ n − K − log₂ L − O(log n).

### Crossings cannot be avoided by picking partners adaptively

It would be wrong to assume a fresh sign is still fair conditioned on
H being good. First work on the **unconditioned** cube of n independent
fair signs. Use the same decision tree, even for unbalanced signs. It
terminates because all sign patterns define valid distinct weights.

Fix any red/blue colouring of the labels, invisible to the algorithm.
Consider just first reads i against j with i red and j blue, i < j.
Let T_RB and X_RB be their total and crossing counts. For analysis,
reveal all blue signs in advance. At each first read, the pair has
already been chosen using earlier answers. If the read is counted,
its still-unread red sign is independent and fair even given the blue
signs. Thus the increment of T_RB/2 − X_RB is conditionally ±1/2
with equal probability on counted reads and zero on others. Pad to n
first reads with zero increments after termination.

For any λ > 0 the conditional exponential moment of each increment is
at most cosh(λ/2) ≤ exp(λ²/8). Iterating and using Markov's inequality
with λ = 4u/n gives

    Pr[T_RB/2 − X_RB ≥ u] ≤ exp(−2u²/n).

Conditioning on G costs a factor of at most 2^K. Taking
u = √((K ln 2 + 2 ln n)n/2) gives conditional failure at most 1/n².
The difference is bounded above by n, so on G

    E[T_RB/2 − X_RB] ≤ u + 1/n.

Now average over independent fair colours. The algorithm does not see
the colouring. Every realised first-read pair qualifies with probability
1/4, whether crossing or internal. Consequently

    E[X] ≥ E[T]/2 − 4u − 4/n = n/2 − O(√n log n).

Together with the internal lower bound this proves §3. For a Las Vegas
algorithm fix its coins and average. Almost every coin sequence is
correct and terminates on all orders simultaneously because there are
only finitely many orders. Some fixed input therefore has expected cost
at least the distributional bound.

## 4. Many good halves in one binary matroid

Use an r by 2r matrix of independent fair binary entries. Fix H of size r.
The following probability estimates are for this fixed H before averaging.

**Rank defect.** The first r−k columns of H are independent with probability
at least 1/4, by the product bound ∏_{j=1}^r(1−2^{-j}) ≥ 1/4. Each remaining
column lands in their span with probability 2^{-k}, independently.
Thus the event rank(H) = r−k has probability at least 2^{-k²}/4.
In what follows condition on this rank event alone, without specifying
which columns are independent.

**Connectivity.** The kernel on H is then a uniform k-subspace of the
binary r-space by invertible column symmetry. A basis of that kernel
as rows represents the dual of M|H. Its distribution as a row space is
that of a fair k by r matrix conditioned on full row rank. Meanwhile,
projecting the outside columns modulo the span of H gives an independent
fair k by r matrix representing M/H.

A fair k by r matrix represents a connected rank-k matroid with probability
1−o(1). The probability of a zero column is at most r 2^{-k}, and that of
row-rank failure at most 2^{k−r} by a union bound on row combinations.
With neither failure, disconnection implies all columns lie in the union
of two complementary positive-dimensional subspaces (span one component
and the rest). There are at most 2^{2k²} ordered pairs of subspaces by
listing padded generators. Each such union occupies at most 3/4 of the
space for k ≥ 2, giving failure probability at most 2^{2k²}(3/4)^r.
Conditioning on full rank preserves the 1−o(1) estimate. Duality preserves
components. This proves both connectivity conditions with high conditional
probability.

**Two disjoint bases.** Split H into two fixed nearly equal parts.
Conditioned on rank(H) = r−k, each part is independent with probability
1−o(1): a given nonzero vector lies in the uniform kernel with probability
(2^k−1)/(2^r−1), and there are at most 2^{⌈r/2⌉+1} vectors to check.
Split the outside columns into two groups of matching complementary sizes.
Given H with the two parts independent, extending each part using its own
outside group succeeds with probability at least 1/4 independently.
This follows by projecting to the quotient by the span of that part.
Hence both succeed with probability at least 1/16. Subtract the o(1)
connectivity failures. No independence between connectivity and these
extensions is needed.

**Optional uniform rank bounds.** The two estimates in [COVERS.md](COVERS.md)
also hold here with exponentially small failure. For each nonempty column
subset its sum vanishes with probability 2^{-r}. For the dual, conditional
on full rank, the kernel is a uniform r-subspace, so the same short-vector
union bound applies to a uniform full-rank dual representation. Every fixed
r-submatrix is fair and square, hence has nullity ≥ t with probability
at most 4 · 2^{-t²}. Union bound over all halves for t = ⌈2√r⌉ and use
complementary dual nullities. Full rank itself fails with probability
at most 2^{-r}. Exponentially small failure is negligible compared with
2^{-k²}.

Thus for each H the joint event of goodness, two bases, and the optional
uniform bounds has probability Ω(2^{-k²}). Summing its indicator over
all H and averaging gives one fixed binary matroid with all the promises
and at least Ω(binom(2r,r) 2^{-k²}) good halves. This proves the count
used in §1.

## Limits

These constants are lower bounds on worst instances, not on each binary
matroid. Free matroids take no comparisons. Every connected n-element
matroid requires at least n−1, attained by binary rank one. The optional
rank bounds give an O(n) expected upper bound on this hard family.
The proof does not show that *all* binary matroids admit O(n) comparisons,
or that either leading constant is optimal.
