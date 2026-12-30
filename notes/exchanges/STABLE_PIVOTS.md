# Pivot a set without sorting its pairs

[One partition for every interleaving](STABLE_CELLS.md) splits overlapping temporary batches into independent minors and checks all proposed batches in expected linear additional comparisons.

[Sorting both projection unions](../projections/SMALL_STABLE.md) finds every stable batch of at most t pivots in deterministic O(n + w log(w+1)) comparisons for actual combined union size w.

[Sharing a cover across a tree](../prediction/SWITCH_COVER.md) charges repeated
violations once per constant-sign run. A single ordinary cover
suffices for an arbitrary sequence of feasible unordered swaps
retired immediately after each batch.

Fix a basis B and a strict cheap-first order. Call B the rows and
the other labels outsiders. A reciprocal improving pivot takes an
outsider x cheaper than a row b, where x is the cheapest outsider
exchangeable for b and b is the dearest row exchangeable for x.
Contract x, delete b and continue with the remaining rows.

**Which unordered batches could we perform this way?** Two ordinary
projections characterise them. They form the ideals of a partial
order on the improving dots of the [rank profile](RANK_PROFILE.md).
This order can be much shallower than interval nesting.

Even when the tests disagree, two solves can turn k displaced rows
of an arbitrary local improvement into k certified winners and k
certified losers. The local and residual error intervals then pack
together into the original intervals. This strengthens the
[rectangle budget](PROFILE_BUDGET.md) at the price of another solve.

## Two unordered tests

For U ⊆ B let f(U) be the outsiders selected after contracting B − U
and optimising on everything else. For X outside B let g(X) be the
rows displaced by greedy on B ∪ X. The second map is the first in
the reversed dual. Call (U,X) stable if

    f(U) = X,       g(X) = U.

Both maps are monotone by the greedy rank test and neither increases
size. Thus stability implies |U| = |X| and both solves lift to
C = (B − U) ∪ X. Every x in X wins globally since contraction only
makes its test harder. Every b in U loses globally since rejection
persists on enlarging a restriction.

**Verification costs expected O(n) comparisons.** Check feasibility
and equal sizes first. At C check that no improving exchange touches
X or U. Exchanges dropping X are the test for optimality after
contracting B − U. Exchanges bringing in U are the test on B ∪ X.
Use [batched extrema](../../THEORY.md#verification-and-sampling) in both
directions. A whole proposed sequence of disjoint batches on successive
minors can be verified together. The proposal fixes the unweighted
minors and sets, and each retired label asks for only one extremum.
On a uniform matroid taking the entire cheap outside half can pass
even when listing the [individual partners](RANK_PROFILE.md#progress-and-limits)
would sort.

## Exactly the legal batches

A reciprocal improving pivot with x in X and b in U is forced in
each test problem. The reference exchange graphs are induced, so
x wins by the fundamental cocircuit minimum and b loses by the
circuit maximum. Contracting x and deleting b preserves all remaining
optimum bits. Thus stability before this pivot is equivalent to
stability of the reduced pair afterwards. This proves that every
legal sequence gives a stable pair.

Conversely take any nonempty stable pair. For each b in U its
cheapest exchangeable outsider exists, beats b and belongs to X.
Indeed the singleton release wins it, and f is monotone. The row
cannot win that release because it loses even on B ∪ X. Dually the
dearest exchangeable row of each x in X belongs to U and is dearer
than x. Follow these preferences. Each change of partner strictly
improves that side's choice, so a reciprocal pair is reached. Pivot
and apply induction.

By the profile pivot lemma the removed dots are exactly those with
rows in U and their starts are X. The local problem on U and X,
contracting B − U, has precisely those dots since the same sequence
works there by induced exchanges. All remaining dots are unchanged
in the residual minor. Even replacing B by C on the original ground
preserves the remaining **improving** dots. Each remaining interval
shrinks with its left endpoint fixed by [restriction thinning](PROFILE_THINNING.md)
since C is optimal on B ∪ X. The sum of interval lengths drops by
exactly the sum of the removed lengths, since it equals the sum of
basis positions minus the sum for the global optimum. Thus none of
the surviving intervals shortened.

## The dependency order

Write G for the global optimum. On subsets of B − G, f preserves
size since each released row still loses after contraction. Dually
g preserves size on subsets of G − B. For two stable pairs their
intersections map into one another by monotonicity. The two size
inequalities force equality. For unions the inclusions reverse
and the same reasoning works.

Identify each stable pair with its set of improving dots. Say i
precedes j if every stable set containing j contains i. This
preorder is antisymmetric since a complete single-pivot sequence
separates any two dots. Such a sequence exists by stability of
(B − G,G − B). Intersect all sets containing j to get its principal
ideal. Taking unions gives every ideal. Thus possible sequences
are exactly linear extensions on ideals. After each legal prefix
the next dot is legal by applying the reduced-pair equivalence to
the ideal enlarged by that dot.

Any ordering with containing intervals first works, since every
remaining inclusion-maximal interval is reciprocal by the
[minimal rectangle argument](RANK_PROFILE.md#one-round). Thus
dependencies require containment. The converse fails on arbitrarily
many nested independent parallel pairs. The exact number of nonempty
parallel rounds is the height of this order, by removing all minima
each round. This refines the nesting bound at the same expected O(n)
comparisons per round. The height can still be linear.

## When the batch is unstable

Release any S ⊆ B and T outside B. Contract B − S, delete all other
outsiders and solve. Let U be the k displaced rows. Compute

    X = f(U),       Y = g(X),       J = (B − Y) ∪ X.

**Exactly k correct changes on each side.** Each b in U still loses
when we contract the remaining rows of S and admit all outsiders.
Hence X has size k and consists entirely of global winners outside
B. All of X survive restriction to B ∪ X. So |Y| = k, every y in Y
is a global loser and J has k fewer mistakes. After the local answer
both auxiliary problems have rank k in the appropriate polarity.
By [repair](../repair/REPAIR_FRONTIER.md) with [FLOOD](../general/FLOOD.md) the additional
expected cost is O(n + k L log(2L)) with L = (1+log* n) log₂²(2+2log* n).
Only U is needed from the local answer.

**One bijection of intervals.** The disjoint union of the improving
intervals of the local problem and those of J maps bijectively to
the old improving intervals, each inside its image.

* For a local interval [x,b], use the interval [y,b] in the f(U)
  solve. Extra contractions and available outsiders preserve every
  successful spanning test for b. Thus y ≤ x by the
  [partner test](PROFILE_THINNING.md#why-an-endpoint-can-only-move-inwards).
  Send it to the old interval starting at y. Its end is at least
  b by [projection containment](PROFILE_BUDGET.md#independent-thinning-inside-the-sample).
  These images use exactly the starts in X.
* Each interval of J uses its own start, with end weakly earlier
  than originally by restriction thinning. Its starts are precisely
  the remaining missing winners, disjoint from X.

This works simultaneously for **every** upward closed family of
intervals, even one chosen after the two solves. The maps compose
across adaptive changes of basis. In particular after random release
the [independent product thinning](PROFILE_BUDGET.md#independent-thinning-inside-the-sample)
can be subtracted from the old count for all those families on the
same coupling. A rectangle bound alone would not justify this for
unions of rectangles.

Beware that (Y,X) need not be stable. Take the binary columns
10, 11, 01, 10 in that order, numbered 0 through 3. Use B = {2,3}
and release {1,2}. Here U = {2}, X = {1}, Y = {3} and J = {1,2}.
Forcing row 2 instead gives {0,2}.

## Checks

[StablePivots.lean](../../LinearMatroid/StablePivots.lean) proves the
lattice operations from monotonicity and size identities, and
assembles the two injections from the endpoint bounds.
[RankProfile.lean](../../LinearMatroid/RankProfile.lean) covers the
single pivot rank identities. The greedy interpretation, poset
and comparison arguments are written proofs.

[Pivot enumeration](../../scripts/check_stable_pivots.py) compared all reachable
endpoint sets with the two tests on 4,440 binary and Vámos instances.
[Join tests](../../scripts/check_profile_join.py) checked the explicit interval
map on 59,080 samples including every five-label binary presentation
with a displayed coordinate basis of rank one through four.
