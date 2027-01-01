# Filter individual occurrences in an arbitrary matroid

[Downset replay](../packets/DOWNSET_REPLAY.md) removes the reverse cutoff family by recursing on fewer keys while keeping the original matroid and order promise.

[Unsorted packet thresholds](../packets/PACKET_THRESHOLD.md) test all extreme
rules against a sparse sample in expected linear comparisons and
give nearby pointers under inverse logarithmic switch decay.

[Releasing a small core](../repair/CORE_REPAIR.md) improves repeated-key
count repair to O(n + k H log₂²(2H) (1 + log₂ b)) expected
comparisons, where k is the total absolute count error,
H = 1 + log* n and b = ⌈log₂(2 + log₂(n+1))⌉. New outside winners
are charged once along a path of samples.

[Count repair](../repair/COUNT_REPAIR.md) now handles arbitrary repeated keys
and charges net errors in predicted win counts across the whole family.

[Spanning at logarithmic cost](SPAN_BATCH.md) improves the filter to
expected O(n log₂(2+r/n)) given the sampled optimum.

A rank-r matroid has arbitrarily many occurrences of n weight labels.
The unknown order is on the labels. Within each label break ties by a
fixed public occurrence order. We want the actual canonical minimum
basis, counting only comparisons of labels.

**Filter theorem.** Sample whole labels independently with probability
1/2. Given just the sampled optimal basis, in expected O(n+r) additional
comparisons we can keep a set containing the true optimum with

    E number of retained occurrences = 2 E sampled rank ≤ 2r.

This is stronger than [keeping entire labels](../graphic/LABEL_FILTER.md).
For example a single surviving label can have arbitrarily many
occurrences, even after loops and parallel copies are removed.

**Consequence.** On each fixed order arbitrary repeated-key matroid
optimisation costs expected

    O(n + r (1 + log₂ log₂(2+r))²)

comparisons, independent of the occurrence count. For a restriction-closed
class with an ordinary linear comparison solver one double logarithm
suffices. We can always cap the cost by sorting the labels.

## 1. Spanning the positive neighbours

Here is the underlying comparison problem. Each centre x in X has
a known nonnegative integral monotone submodular function f_x on
subsets of the common labels Y, normalised to zero at the empty set.
The two sides can overlap. Write P_x for the labels y in Y heavier
than x. Find any H_x ⊆ P_x with f_x(H_x) = f_x(P_x). Let

    K = Σ_x f_x(P_x).

**Lemma.** Expected O(|X| + |Y| + K) comparisons suffice. In particular
a function can be the number of groups hit, giving [grouped
reporting](GROUP_REPORT.md). No upper bound on a single increment is
required.

Keep a set A_x of positive labels already found, initially empty.
At a call with remaining column set T do the following.

1. For each active centre find the heaviest y in T with positive
   marginal over A_x. This is one [set maxima](../../THEORY.md#verification-and-sampling)
   batch, since eligibility is structural. If none exists or the
   heaviest is no heavier than x, retire x. Otherwise add y to A_x.
2. Recurse on the surviving centres and an independent fair thinning
   T' of T, sharing coins across centres. Stop on an empty side.
3. On return request all comparisons of surviving x with y in T
   still having positive marginal over its updated A_x. Guess y ≤ x.
   Use one [few-surprises graph](BATCH_SELECTION.md#a-graph-with-few-surprises)
   and add all positive replies. Ignore equality of IDs for free.

Zero marginals stay zero as A_x grows, so each call returns with all
positive labels in T spanned, meaning their addition cannot increase
the value. Every descent with x active consumes at least one unit
of its budget. Thus the total number of active centres across calls
is at most |X|+K. Expected column counts sum to at most 2|Y|. These
terms pay for all work except incorrect guesses, at linear cost
per error. Shared comparisons with conflicting guesses can use
any one occurrence's guess.

### The rank bill for surprises

Imagine the entire nested fair thinning T₀,T₁,… even past termination.
Fix x and abbreviate U_j = P_x ∩ T_j, f = f_x. An erroneous request
at level j must be a y in U_j outside U_{j+1} with

    f(U_{j+1} ∪ {y}) > f(U_{j+1}).

Indeed the returned set spans U_{j+1} and y still raises its value.
This implication allows us to forget every adaptive choice of pivots.

By flipping y's thinning coin, the expected number of these misses
equals the expected number of **essential** y in U_{j+1}, those whose
removal lowers f. Each essential y disappears at the next thinning
with probability 1/2. Removing a collection of essential labels costs
at least one unit apiece, by diminishing returns and integrality.
Hence expected errors at level j are at most

    2 E[f(U_{j+1}) − f(U_{j+2})].

This telescopes to at most 2f(P_x). Summing proves the lemma.
This argument replaces the singleton event for groups by a drop
in an arbitrary submodular function.

## 2. How a label uses the lemma

Let F be the sampled optimal basis. Retain its members. For an
unsampled label x write X for its occurrence block. For sampled
label set H let F_H be the members of F bearing those labels. Define

    g_x(H) = rank(X ∪ (F − F_H)) − |F − F_H|,
    f_x(H) = g_x(H) − g_x(∅).

The subtracted cardinality is the rank of the surviving part of F
because F is independent. The function g_x is monotone by diminishing
returns. It is submodular since taking complements interchanges
unions and intersections, adjoining X preserves both, and the
cardinality term is modular. Equivalently f_x is the dual rank
of (M/X) restricted to F, evaluated on whole blocks of F, where
the dual is taken **after** restricting.

Use the lemma with centres the unsampled labels and columns the
sampled labels. The set F − F_{P_x} consists of the cheaper members
of F. They span the cheaper sampled prefix by greedy. Consequently
g_x(P_x) is exactly the number of winners from X if x alone is
restored to the sample.

We receive H_x, which may omit many heavier labels. Pretend that
**every member of F except F_{H_x} precedes x**. Scan X in public
order after contracting this pessimistic prefix, and retain its
winners. This needs no comparisons. The prefix contains the true
cheaper part of F, so each retained winner also wins in the true
single-label restoration. Their counts agree by equality of g_x.
Hence even the occurrence IDs are exact. Finally every full winner
survives restriction to the sample plus its own block.

## 3. Cost and recursion

For each label, the number of greedy jumps over the sampled cheaper
prefix depends only on coins of other labels. On sampled labels
these numbers sum to the sampled rank. Thus the expected sum over
all labels is twice expected sampled rank. This is exactly the size
of the list we retained. The lemma's K is bounded by the sum on
unsampled labels alone, hence E K ≤ r. Its comparison guarantee
applies conditional on the sample.

To solve from scratch put B = 1 + log₂ log₂(2+r). Handle r = 0
directly. Recursively sample for ceil(log₂ log₂(2+n)) levels, then
sort the remaining labels. Their expected number is at most
n/log₂(2+n), so this costs O(n). Solve the bottom restriction by
free greedy. On each return apply the filter and solve the resulting
ordinary restriction by [the general comparison bound](../general/CHANNEL_RAMPS.md).
Any comparison of occurrence IDs can be answered by at most one
label comparison, with equal-label ties public. Independent coins
for each solve suffice.

Conditional on entry, the retained count L has expectation at most
2r. The ordinary solve could see a
rare very large L, so use the following tail estimate. At each
positive label the number of jumps is known before its coin, and
is at most r. The total jumps on sampled blocks never exceed r.
Consequently E L² = O(r²). Indeed write a_i for the jumps of block
i in increasing order and σ_i for +1 on sampled blocks and −1
otherwise. Then L + Σ σ_i a_i ≤ 2r. The signed terms are orthogonal
by conditioning on the past, giving

    E L² ≤ 8r² + 2 E Σ a_i² ≤ 8r² + 2r E L ≤ 12r².

Thus expected solve cost per return is O(r B), using
1+log₂ log₂(2+L) ≤ B + O(L/r) for L ≥ r. Label counts sum to
O(n) in expectation. Finally r B (1+log₂ log₂(2+n)) = O(n+r B²):
for n ≤ (2+r)² the double logarithms are comparable, and otherwise
r ≤ √n and the product of double logarithms is O(√n).
For a linear ordinary solver the same calculation drops a factor B.

## Verification scope

[Lean](../../LinearMatroid/OccurrenceFilter.lean) proves the exact fair
sample identity for jumps, the canonical-ID implication from equal
gains and the simultaneous essential-label loss inequality. The
comparison algorithm, probability composition and total cost are
written arguments. [Reference tests](../../scripts/check_occurrence_filter.py)
compare with direct greedy on every sample of 300 random small
binary examples. They simulate the graph and maxima primitives.
