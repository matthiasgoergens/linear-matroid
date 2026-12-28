# Read a menu of bases through its first disagreements

A menu of candidate bases may be too large for a tournament. It can
also be awkward to encode on a [tree](CHOICE_TREE.md). Here is a
different sufficient condition. It uses just the binary incidence
vectors of the candidates. Throughout, keys have a strict total
order and only comparisons of keys are charged.

For any subset S of labels, let D(S) collect the first disagreements
on S of **all pairs** of candidates. Pairs agreeing throughout S
contribute nothing. Equivalently, reading S in cheap order, keep
a coordinate exactly when it splits at least one current class of
identical prefixes. Put d = max |D(S)|. One can take the maximum
over all orders too, to obtain an unweighted bound.

**Theorem.** With d ≥ 1, we can learn D(E) in sorted order in expected

    O(n + d log(2d) (1 + log(n/d)))

comparisons on each input. For d = 0 the menu has only one distinct
answer. The constant is independent of menu size. The sorted answer
gives the lexicographically best candidate, hence the exact minimum
basis if listed. A single [verification](../../THEORY.md#verification-and-sampling)
checks success even without a promise.

In particular a single menu of affine dimension
O(n / (log n log log n)) over **any field** containing the optimum
suffices for expected linear comparisons. It may contain exponentially
many different bases. No representation of the matroid is required.
The same bound on log menu size alone does not follow here.

## The filter

On T take an independent half sample S. Recursively obtain sorted
D(S). For each x in T keep x iff some pair differing at x agrees
on the sampled labels strictly cheaper than x.

This costs at most one comparison per x. Sweep D(S) for free until
the first time every current class is constant at x. If constant
from the start, discard x. If never constant, keep x. Otherwise
let z be the column making it constant. Keep iff x ≤ z. All skipped
sample columns leave the partition unchanged. Thus z is the *latest*
sampled first difference among pairs differing at x.

Every first difference on T survives. Moreover a sampled label
survives exactly when in D(S). The keep test ignores x's own coin,
including when x = z. Hence the expected number of survivors is
twice the expected size of D(S). Sort all survivors and scan for
splits. For every pair with a difference the first one is present,
so this returns precisely sorted D(T). This is the column filter
from [table routing](../projections/TABLE_ROUTE.md) with no recursion on the rows.
An arbitrary number of rows is affordable because we retain the
ordered splitting columns.

Stop at one label. Even a repeated half sample equal to T causes
no termination issue. For nested samples S₀ = E, S₁, ...,
E|Sⱼ| = n/2^j, so the probability of still having a nonempty sample
goes to zero. We may imagine continuing the sampling past the stop.
The expected sum of filter costs is at most 2n. Sorting survivors
with mergesort gives the more precise bound

    O(n + ∑_{j≥0} E[ |D(S_{j+1})| ceil(log₂(max(1,|Sⱼ|))) ]).

Condition on Sⱼ before using the own-coin identity. For the simpler
displayed theorem one may stop instead at |T| ≤ d and sort T,
given an upper bound d. Alternatively, in the sum bound the first
ceil(log₂(n/d)) terms by d ceil(log₂ n) each. For subsequent terms
use |D(S_{j+1})| ≤ |Sⱼ| and log₂(max(1,m)) ≤ log₂ d + 2m/d.
The binomial second moment is at most μ+μ² with μ = n/2^j.
This tail costs O(d log(2d)). The extra d log²(n/d) in the initial
terms is O(n). Thus d need not be known.

## Which menus qualify?

If a coordinate is a function on the menu of previously read
coordinates, it cannot split. In particular take a reference row
and subtract it from all rows over a field. Each splitting column
is independent of its predecessors, since any linear combination
would force equality on every pair agreeing earlier. Column rank
equals affine dimension of the original rows. More generally the
unweighted d is exactly the maximum length of a sequence in which
each coordinate is not determined by its predecessors. Put a
witnessing sequence first for one direction, and omit nonsplitting
columns for the other.

A nonlinear example has one label pair per nonzero vector in F₂^k.
Allow exactly one label from each pair, with its choice given by
the inner product with a common unknown k-bit vector. Real affine
dimension is exponential in k (the nonconstant parity characters
are orthogonal under the uniform measure). Binary affine dimension
is k. Use any matroid for which the listed choices are bases, or
discard infeasible choices before running the algorithm.

For a limitation, the family of all bases of the rank-one uniform
matroid has d = n−1. The problem itself needs just n−1 comparisons.
Even the full-order count can be misleading. Take k disjoint pairs
encoding a binary identifier and 2^k more pairs encoding its one-hot
vector, one choice per pair. Reading identifiers first gives k
splits. Restricting to the one-hot pairs gives 2^k−1. This explains
why the sampling profile matters.

## Consequence for arbitrary matroids

A linear-cost preparation on a [hard prior](POSTERIOR.md) cannot
give, with constant probability, a menu containing the optimum and
having the above small unweighted dimension. Otherwise run the
filter and verify, as in the [short-list argument](RARE_SCALE.md).
For an order-dependent small profile one can instead cap comparisons
at a large constant times n, using Markov's inequality on covered
inputs. A missing ingredient is to obtain such menus or exploit
additional structure when first differences are numerous.

[Lean](../../LinearMatroid/MenuFilter.lean) checks the own-coin identity,
the threshold equivalence, preservation and the functional-dependence
test. The expected comparison account is a written proof.

[Reference checks](../../scripts/check_menu_filter.py) compare with enumerating all
pairwise first differences. They also sum the survivor identity over
all half-sample outcomes on three five-column examples under all orders.
