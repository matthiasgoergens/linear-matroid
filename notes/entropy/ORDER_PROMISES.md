# Does entropy sensitivity imply linear decision-tree depth?

For a set S of allowed orders, write T(S) for the least worst-case
comparison depth of a tree correct on S. If S ⊆ R then T(S) ≤ T(R).
Simply use a tree for R on S. This is a fact about optimal worst-case
depth. Restricting to S can increase the *mean* depth of that very tree
by removing its easy inputs.

The [entropy theorem](ORDER_ENTROPY.md) gives one algorithm A with

    E[C_A] ≤ O(n + log(n!) − H)

for every distribution of entropy H on strict orders. On a uniform
promise S, H = log |S|. The bound becomes weaker as S shrinks.
Monotonicity cannot turn this family of upper bounds on averages
into an upper bound on T(all). Here is a counterexample to any such
general inference, followed by the extra structure available for bases.

## A one-bit problem with the same entropy theorem

Given two arrays of m labelled keys each, n = 2m, decide whether their
relative orders agree, i.e. whether the same permutation of indices
sorts both arrays. Allow comparisons between any two keys.

**Worst case.** Restrict attention to inputs with every A key below
every B key. Write an input as a pair of permutations (σ,τ).
Every comparison about one array depends on its permutation alone.
Every cross comparison is constant. If two different yes inputs
(σ,σ) and (τ,τ) reach one leaf, the no input (σ,τ) follows the same
path. Hence there must be at least m! yes leaves. The depth is at
least log(m!) = Ω(n log n). This holds even for arbitrary binary
questions about either one array at a time.
[OrderEquality.lower](../../LinearMatroid/OrderEquality.lean) verifies this
last counting argument on permutation pairs.

**Entropy-sensitive algorithm.** Process indices in their given order.
While the two prefixes agree, binary-insert the next A key in the
common sorted index list. Check whether the corresponding B key fits
between its designated neighbours in B, using only the existing
neighbours at either end. Stop at the first failure. If K is the
longest agreeing prefix, the cost is O(n + log(K!)), including the
possible final failed insertion. The tree is fixed independently of
the distribution.

Among all n! orders, exactly n!/k! agree through the first k positions,
because the two induced orders there are independent and uniform under
the uniform law. The event K=k is a subset. For any distribution Π,
the conditional entropy bound gives

    H(Π) = H(K) + H(Π | K)
         ≤ log(m+1) + log(n!) − E[log(K!)].

This proves precisely the same O(n + log(n!) − H(Π)) guarantee.
Under uniform orders the expected cost is even constant by the
factorial tail. Every yes answer has a certificate of 2(m−1)
comparisons along the two sorted chains. Every no answer has a
certificate of two comparisons witnessing a disagreement. Thus even
linear certificate size and a one-bit output do not rescue the inference.

There is a particularly sharp illustration of the promise issue.
Promise A < B as above, and take the uniform distribution on those
(m!)² inputs. Its entropy deficit is log binom(2m,m) ≤ n. It has
linear average cost and superlinear optimal worst-case depth **on
the same promise**. If we narrow it to diagonal pairs only, optimal
depth drops to zero, yet the displayed algorithm can still do all
the insertions. A uniform distribution on a known yes-only promise
cannot prove worst-case hardness for promise-aware algorithms.

## What makes matroids different?

For a fixed basis B, its entire answer region is the set of linear
extensions of one height-two partial order. Require b before e for
each b in B and e outside B with B−b+e a basis. Necessity follows
by exchange, and sufficiency by greedy on fundamental circuits.
The same description restricted by any previous comparison transcript
just adds more inequalities, possibly making the region empty.

The equality example has m! disconnected yes pieces under A < B.
No single partial order can describe that yes region. Indeed any
comparison valid for two different diagonal orders is also valid
for their mixed pair under the separation promise. A proof for
matroids can exploit information the entropy bound alone forgets.

A sufficient research target is the following comparison problem.
Given a partition of all permutations into k classes, each the linear
extensions of one height-two poset, can one locate the class in
O(n + log k) worst-case comparisons? For matroids k ≤ 2^n.
One can start with just the partitions coming from fundamental
exchange inequalities. The generalisation is a question here.

Dropping the height condition would already encompass [set maxima](../../OPEN_PROBLEMS.md#set-maxima).
Each output vector specifies one poset by requiring the reported
winner of each set to beat its other members. For m sets there are
at most binom(n+m−1,m) feasible vectors. To see this, count how often
each label wins. If two different feasible vectors had the same
histogram, evaluate both with weights realising the first. The first
wins termwise and strictly somewhere, but their sums are identical.
For m=n this gives only O(n) bits of output entropy. It is a useful
warning about the strength of the proposed generalisation.
