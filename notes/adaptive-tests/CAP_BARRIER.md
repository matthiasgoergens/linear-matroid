# One batch of capped matroid answers can miss the decisive pairs

[Sampled certificates](CAP_REPLAY.md) also face a superlinear
budget obstruction, even revealing the local overflow answer.

Consider an algorithm that prepares arbitrary auxiliary matroids
on subsets of the same n keys, each with a reference basis B and
cap t ≥ 0. A request returns its optimum G if |G − B| ≤ t and
otherwise reports overflow. We even allow these extra reports:

* the first t+1 members of G − B in price order, or all if fewer,
* the last t+1 members of B − G in price order, or all if fewer.

There is one occurrence per key per request. Reversing the order
is allowed by duality. Choose all requests before seeing any prices.
The decoder sees the reports and the coins. It may be arbitrary.

**Theorem.** On binary input matroids given as two disjoint bases,
predicting a rank-sized set with at most n/96 expected misses on
every order requires

    E Σ (1+t)² = Ω(n² / log⁶ n)

on an infinite sequence of sizes. The auxiliary matroids need not
be binary. A single full-rank budget or all pairs give O(n²).

This is a bound on the **budget** used by [capped batch
correction](../batches/CAPPED_BATCH.md). It rules out one fixed batch with
linear budget as a black box for [constant-error prediction](../repair/PREDICT.md).
The extra lists are a particular valid choice of certificates, so
this also applies to a decoder required to work for *any* valid
choice. We do not show that the capped algorithm computes these
particular lists cheaply. Its specific witnesses could carry other
information. We give no comparison lower bound for a solver that
uses its internal trace or adapts its requests.

## Hide the relevant comparisons

Use the [hidden translation](SHIFT_PAIRS.md#a-hidden-translation)
matroid on n = 12r labels, r = 3^k. A uniform shift d in the
k-dimensional space over the field of three elements puts each
auxiliary label either before all targets or after them. For each
selector this early predicate is j+s·d = 0. Mates are always early.
After the early auxiliaries the targets form 2r parallel pairs,
and the cheaper member of each wins. Across all shifts each possible
target pair occurs at most once, giving 2r² distinct addresses.

Independently put each target early, middle or late with probabilities
1/4, 1/2, 1/4, using the same padding for all shifts. Between the
two auxiliary groups order the targets by these three parts. Use
fixed ID order in the outer parts. In the middle present the traces
of the pairs as consecutive blocks in any fixed block order. Give
each complete middle pair an independent fair orientation.

Call an address exposed if it is a complete middle pair and its flip
can change some report, for some setting of the other orientations
at its shift. The decoder may learn the shift and padding for free
after choosing requests. An unexposed complete middle pair costs
one expected bit of symmetric difference even then. There are r/2
complete middle pairs in expectation at a uniform shift. Since
2n/96 = r/4, the expected number of exposed addresses summed across
all shifts must be at least r²/4.

## The rank seen through the middle

Fix one request N with basis B. Intersect all sets below with its
ground. Write T for targets, A_d for early auxiliaries, L_d for late
auxiliaries. Define

    R_d = rank(A_d ∪ T) − |B ∩ A_d|.

Write R*_d = rank*(L_d ∪ T) − |L_d − B| for the corresponding
quantity in the reversed dual. These can differ. Both are independent
of the padding.

Let E be the early targets. At the start of the middle, the surplus

    Z_d = rank(A_d ∪ E) − |B ∩ (A_d ∪ E)|

is at most the number of outsiders already selected. Moreover Z_d
stochastically dominates Binomial(R_d, 1/16). To see it, contract
B ∩ A_d. Take the rows B − A_d against the columns (A_d ∪ T) − B.
If all columns precede all rows, their winning count is R_d. Keep
each target column with probability 1/4 and each target row with
probability 3/4, retaining all other rows and columns. The retained
rows are precisely those outside the early prefix. Contract removed
rows and delete removed columns. The winning column count is now
Z_d. These coins are independent across targets. Couple to a common
rate 1/4 subsample and apply [two-sided thinning](../sampling/SHARED_SAMPLE.md#two-independent-thinnings).
The dual has the identical argument using late targets.

Put K = ceil(64(t+4 ln n)). Except with probability at most 2r/n⁴,
every shift with min(R_d,R*_d) > K has both surpluses greater than t. Indeed
Pr[Z_d ≤ t] ≤ 2^t (1−1/32)^R_d by the generating function at 1/2.
Use a union bound. At these shifts the first t+1 winning outsiders
are already settled before the middle, and the dual statement
settles the last t+1 losing rows. Overflow is certain. No middle
flip can change the report.

## A common contraction for all remaining shifts

Take D = {d : min(R_d,R*_d) ≤ K}. If empty skip this step. Put C_d = B ∩ A_d
and X = T − B. Then

    rank(C_d ∪ X) − rank(C_d) ≤ K.

For R_d ≤ K this follows by inclusion. To see why it also follows
from R*_d ≤ K, consider the dual target rows Y = T ∩ B as outsiders
in the dual and put U = L_d − B. By dual rank,

    rank*(U ∪ Y) − |U|
      = rank(A_d ∪ X ∪ (B ∩ L_d)) − |B ∩ (A_d ∪ L_d)|
      ≤ R_d.

The inequality holds because X ⊆ T and adding the late auxiliary rows increases
rank by at most their number. Interchange primal and dual to get
the desired bound by R*_d. Thus **both** target projections are
small whenever **either** full rank is small.

The same bound with C = ⋂_{d in D} C_d holds with K multiplied
by h = 1+k+k(k+1)/2. Two observations are important.

1. The intersection needs at most h shifts. For each auxiliary row
   its absence indicator on D is a polynomial of degree at most two
   over the field of three elements, since a selector is absent
   exactly when (j+s·d)² = 1. Take a basis among the evaluation
   vectors of all monomials of degree at most two at points of D.
   Vanishing on the chosen points implies vanishing throughout D.
   This also works for the complementary indicator in the dual.
2. The function f(U) = rank(U ∪ X) − rank(U) on subsets of B is
   nonnegative and submodular. The subtracted term is modular by
   independence. Hence f(U ∩ V) ≤ f(U) + f(V). Iterate over the
   chosen shifts.

The important feature of C is that it was fixed **before** the
padding coins. In N/C on X mark every target outsider outside the
closure of the early target outsiders. Every middle outsider that
can win at any shift of D is marked. Its predecessors contain C
and the early target outsiders. Similarly in the reversed dual
mark target rows using late target rows as the sample. Every
middle row that can lose at a shift of D is marked there.

In a rank-a matroid with independent quarter sampling, the number
outside the sample closure has second moment O((1+a)²). Scan in a
fixed order, trying a coin only when a label raises rank over earlier
retained labels. Every label outside the final closure required a
trial. There can be at most a successes. Extend the tape to the
(a+1)st success and use its second moment 16(a+1)² + 12(a+1).
Thus the combined marked count has second moment O((1+hK)²).

## Count addresses, not comparisons

An adjacent flip leaves all greedy decisions outside the pair
unchanged, since later predecessor sets are identical. If the basis
changes, each endpoint is a winning outsider or a losing row in
one orientation. If only an ordered list changes, both endpoints
occur in that list in some orientation. Either way both are marked
at shifts in D. Since a pair specifies at most one address, this
query exposes in expectation at most

    O((1+hK)²) + 2r² · 2r/n⁴ = O((1+t)² log⁶ n)

addresses. Sum over requests conditional on the private coins,
then average and compare with r²/4. This proves the theorem.

[Lean](../../LinearMatroid/CapBarrier.lean) checks the dual projection inequality given the rank identity, the rank bound under
intersection of reference subsets and the predecessor test for a
candidate. [ShiftPairs](../../LinearMatroid/ShiftPairs.lean) contains the
fair-bit loss argument. The selector dimension, probability bounds
and overall reduction are written proofs. The [test](../../scripts/check_cap_barrier.py)
checks the rank identities and marking implication on auxiliary
binary queries, enumerating middle orientations.
