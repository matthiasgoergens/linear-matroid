# Searching spans of any fixed number of endpoints

[Rank-only sparse search](RANK_SPARSE.md) now removes the representation requirement.

Let A and O be bases of rank r over any field. Order A by hidden
dates. After contracting each suffix of A, suppose the nonloop
parallel classes of O have independent representatives. Given q
targets, for each find at most k members of O spanning the target
after contracting as short a suffix as possible.

**For each fixed k this takes expected O(r+q) comparisons.** More
explicitly, for r,k positive the cost is

    O(r k² (log(2+q/r) + k log(k+1))).

This extends [field pair search](PAIR_ROUTE.md). For k=2 there is
also a [rank-only algorithm](RANK_PAIR.md). Here the ability to
subtract a term matters. We can query larger supports against the
old two-endpoint solution. To iterate with larger supports we would
also need to optimise the new order and recover the independent
parallel classes. Neither follows from this theorem.

## Where the coefficients come from

Use A as coordinates and add the zero row to O. Normalise nonzero
rows by their first nonzero entry using one batch of minima. Each
date splits one prefix class in two, since there is one distinct
nonzero prefix per unit of retained rank. Store the
[table tree](../projections/TABLE_ROUTE.md), with an edge witnessing
each split.

At every cut a target has a unique expansion on the distinct
nonzero prefixes. The coefficients are the sums of the terms in
each such class in **any** expansion using stored rows. Its minimum
number of terms is the number of nonzero coefficients. This number
can only increase with the cut.

Solve budgets h = 1 through k. The empty expansion starts budget
zero. Given the previous best expansion, find its first mismatch j
by shared minima. An exact answer is finished. At j we need at least
h terms, since otherwise the previous optimum went further.

We can read the unique expansion through j without learning which
dates precede j. Group the old terms, the zero row and the two
witnesses of the split by agreement strictly before j. For each
pair ask for the earliest differing date with j added as a sentinel.
Sum the coefficients in each nonzero old class. Unsplit classes
keep their totals. Subtract their contributions at j from the
target entry to get b. If a nonzero class of mass m splits into
rows with entries u,v, the new totals satisfy

    f + g = m,      uf + vg = b.

The determinant is nonzero. For a split of the zero class only
the new nonzero child needs a coefficient, namely b divided by
its entry. Drop zeros. This procedure even handles a previously
unused nonzero parent splitting into two cancelling terms.

If more than h terms are needed, keep the previous answer. Otherwise
exactly h are needed. **Every** h-term answer reaching j has one
term in each active class and no others. Its coefficient multiset
is now known, even over an infinite field. The remaining problem
is to place these h coefficients on stored rows, allowing repetitions.
One placement reaches j, so solving that problem globally is safe.

## Placing fixed coefficients

Batch together the targets for this budget, each with its own list
of coefficients. The zero row stays available. At recursive calls
on fewer rows use only their split dates. Indeed two placements of
the same coefficients can first differ only at a split. Their class
totals through the preceding prefix agree, including the zero class
by equality of the total mass. Without a split the next entries
agree too. A strictly better placement therefore stays strictly
better after dropping nonsplit dates, even for external targets.

For l nonzero rows and h terms, sample the zero row and a uniform
floor(l/(h+1)²) of the others. Use the table tree and nearest sample
search to find the sample splits and maximal sample-free prefix
classes, as in [one sample layer](PAIR_ROUTE.md#one-sample-layer).
Recurse on the sample with unchanged queries. For each returned
placement find its first mismatch j on the current split dates.
Keep exact matches. If both children at j meet the sample, keep
the answer too.

Indeed, any improvement must use a child missing from the sample.
Otherwise move each term to a sample row in its class through j.
For classes outside the split that do not meet the sample, their
total is zero by agreement with the sample answer before j. All
terms in such classes can move together to the zero row. This
would give a sample improvement, a contradiction.

When one child is missing, take its maximal sample-free block.
When both are missing, take the block containing the parent.
These are identified by departure j in the first case and by
looking up either witness in the second. Try every row in that
block with every coefficient position. Subtract the chosen term
from the target and batch all resulting (h−1)-term queries on
the current rows. With no terms the only placement is empty.
With just the zero row use it throughout. Compare all completed
trials and the incumbent by shared first mismatches and maxima.
If any improvement exists we have tried a term of an optimum.

## Why even unsuccessful trials are cheap

Fix an optimal tuple before sampling. If the sample optimum is
worse, the block contains a member of that fixed tuple. Otherwise
j is the **global** first failure, independent of sampling. The
block contains at least one of the two fixed edge witnesses at j.
Thus we can skip the feasibility test from pair search altogether.
This observation applies also to rank-only pairs.

For a fixed row the prefix classes containing it are nested. If
its sample-free block has size at least t, the smallest such class
of size at least t misses the sample. The probability is at most
exp(−t floor(l/(h+1)²)/l), or zero for classes containing zero.
Summing tails gives O((h+1)²) expected size, using the trivial l
bound when l < 2(h+1)². Hence each query produces O((h+1)⁴)
expected trials including coefficient choices. The block can be
large on a particular draw.

## Comparison bill for variable k

Write Q for the batch size. At a node with l positive the local
expected cost, excluding recursion, is

    O(l [log(2+Q/l) + log(h+1)]).

This uses the table construction and nearest search, and shared
extrema on l keys with the preceding expected trial count, by
concavity. Zero-size and zero-term nodes cost nothing.

For one fixed-coefficient search starting at h, group nodes by
remaining term count b. At each b, count the whole chain of
successive samples from each entering node. The sum of l over
the chain is at most the entering size times 1/(1−1/(b+1)²).
Each node sends at most its own size to the next term count.
The product over b telescopes to less than two. Thus each level
has total size at most 2r.

To control the logarithm, sum l log(2+Q/l) at that level. Sending
a node to its lower-term child increases this quantity in conditional
expectation by at most O(l log(b+1)), by the trial bound. For a
sample chain starting at size s with unchanged Q, use

    log(2+Q/l) ≤ log(2+Q/s) + log(s/l).

The second terms cost O(s) in total since l/s ≤ 4^(−depth)
and x log(1/x) = O(√x). Thus the same telescoping product bounds
the multiplicative growth, with additive O(r log(h+1)) per level.
Summing h levels gives O(r h [log(2+q/r)+h log(h+1)]).
Summing over budgets gives the claim, including the O(h²q)
prefix tests per budget in a single shared batch.

## Scope of checks

[Lean](../../LinearMatroid/SparseRoute.lean) proves that a tight
budget forces the class-ordered coefficient list, given the group
totals. The field argument, recursion and expectation are written
proofs. The [prime-field prototype](../../scripts/sparse_route.py)
materialises the trials. It samples half for h ≤ 5 to limit memory.
This replaces at most five factors in the product by two, changing
only the absolute constant. Its [checker](../../scripts/check_sparse_route.py)
compares against expanding every prefix directly. The batch oracles
use scans. Neither RAM work nor memory is bounded by the comparison
estimate.
