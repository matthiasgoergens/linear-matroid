# Median repair with a logarithmic dependence on missing flats

**Theorem.** Let N be a same-rank relaxation of M whose minors admit a
deterministic linear-comparison basis solver. This includes the relaxation
obtained by imposing actual rank quotas on any laminar family with a root.
A minimum basis of M takes

    O(n log(h + 2))

comparisons, where h is the maximum number of cyclic flats with a strict
rank gap r_N > r_M in a chain. For laminar quotas, counting all omitted
cyclic flats gives a valid upper bound on h.

In fact we can replace h by a quantity t specific to the weight order.
For each cheap prefix P take the flat F = cl_M(P) and remove the coloops
of M restricted to F. Call the result D(P). Count the **distinct** D(P)
on which the ranks differ. That count is t. The algorithm needs neither
t nor h. Break ties consistently by label.

The order of operations matters. A coloop of the prefix might cease to be
one in its closure, as happens with the first member of a parallel pair.
D(P) is flat because the removed coloops are not spanned by the remaining
labels, and labels outside F cannot be spanned either. It consists of the
union of all circuits in F, so these cyclic flats are nested as P grows.

## Algorithm

Think of a call as covering a contiguous weight interval with K the set
of all cheaper labels. Initially K is empty. Work in M/K on the interval.

1. Discard labels already spanned by K. They cannot win. Let T be the
   remaining labels and m their number.
2. Choose **any** M-basis B of K by unweighted operations. In N contract B,
   restrict to T and truncate to the target rank r_M(K ∪ T) − r_M(K).
   Find the greedy basis H of this relaxation. If H is independent in M/K,
   return it.
3. Otherwise partition T into cheaper and dearer halves L and R by linear
   median selection. Solve L with K unchanged and R with K ∪ L contracted.
   Return the union.

Discarded labels need never be compared with a pivot. Conceptually place
the interval boundary just before the first label of R. Any discarded labels
on either side were already spanned by K. Thus the maintained contracted
set has the same M-closure as the conceptual full cheaper prefix, and B is
also a basis of that prefix. No child has to wait for its sibling's answer.

Every independent set of the target extends by B in M and hence in N.
Truncation preserves this inclusion. A solver for the untruncated minor
suffices because we can select the desired number of cheapest labels from
its greedy basis in linear comparisons. If H passes, it is optimal. If it
fails, the split implements ordinary greedy since the decisions after L
depend only on its span. This proves correctness.

## Charging a failed solve

Use the first dependent prefix of H as in [first failure](../structure/CYCLIC_SPLIT.md).
Here the pivot x is only a proof device. Let P be the **original** prefix
through x and Q the active labels through x in this call. Put S = B ∪ (H ∩ Q).

* Before x the relaxed and true counts agree on each active prefix by
  independence and dominance. At x the true rank does not rise, since x
  is spanned by the preceding selected labels together with K. Hence
  r_N(S) = |S| = r_M(P) + 1.
* Thus r_N(F) > r_M(F) for F = cl_M(P). Removing c restriction coloops
  lowers M-rank by c and N-rank by at most c. So D(P) has a strict gap.
  It contains x because x belongs to a circuit in P.
* In any later **disjoint** interval this entire D(P) is already spanned
  by the cheaper prefix. Every later pivot survived step 1, so it cannot
  belong to this D(P). Consequently the two child subtrees use disjoint
  sets of witnesses. A parent may reuse a descendant's witness.

## Summing the charges

At depth d there are at most min(2^d, t) failed calls, each of size at
most ceil(n / 2^d). Up to depth ceil(log₂(t+1)) the total per level is at
most n. Thereafter the failed sizes sum to O(n) by a geometric series
(ceil(z) ≤ 2z for z ≥ 1, and singletons cannot fail). All child calls,
including successful ones, have total size at most the sum of failed sizes.
Add the initial n. This proves the bound.

[SplitCharge.lean](../../LinearMatroid/SplitCharge.lean) proves the failed-size
bound (Nat.log2 t + 7)n for abstract call trees satisfying the size and
witness conditions. Here t ≤ n because gap flats are nonempty and nested.
[CyclicSplit.lean](../../LinearMatroid/CyclicSplit.lean) includes the prefix,
rank-gap and witness separation lemmas. Connecting all the hypotheses to
the algorithm remains a paper proof. [The checker](../../scripts/check_cyclic_split.py)
simulates the algorithm, checking witness disjointness and the final basis.

## What is missing for arbitrary matroids?

In the worst case t can be linear. But every actual witness family is
itself a chain, so **one laminar relaxation tailored to the unknown
order would cover every witness**. This proves no algorithmic bound by
itself. The comparison cost of discovering enough of that chain is the
issue. A sufficient target is to spend O(n) comparisons choosing a
laminar family with bounded expected log(t+2) on each fixed input. The
median algorithm then finishes in expected linear comparisons.
