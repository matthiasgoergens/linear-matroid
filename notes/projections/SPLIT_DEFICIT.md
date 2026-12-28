# Every missed winner can be assigned an earlier repeated date

[Disjoint routes](../adaptive-tests/SPLIT_ROUTES.md) locate the missing winners in a
known network. A matching prediction costs at most the sum of local
rank deficiencies in missed winners.

Use any reference basis B of rank q in any matroid. All labels
compete, using parallel candidate copies of B in projections. Let G
be the full optimum. The [two-row search](ROW_SPLIT.md) gives a
multiset of q dates in expected linear comparisons.

* Record each distinct singleton nominee once.
* In each nominee group build the pair tree. Record the date of
  every edge with multiplicity.

All dates are real. Releasing a pair always allows rank two since its
own copies compete. A group of size g contributes one nominee and
g−1 edges. The distinct recorded dates are precisely U₂ ⊆ G.
Call all but the first occurrence of each date its extra copies.

**Theorem.** Match each winner outside U₂ bijectively to an extra
copy of a strictly cheaper date. Such a matching exists simultaneously
for every prefix of the weight order, in the sense that no prefix
needs to borrow copies from later on. The comparison algorithm need
not find the matching.

Indeed for every cheap prefix P let m(P) count recorded occurrences
in P. Then

    |U₂ ∩ P| ≤ r(P) = |G ∩ P| ≤ m(P).

For the upper bound write f(J) = r(P ∪ (B − J)) − |B − J|,
identifying the copies for rank calculations. This is normalised
monotone submodular on the rows, with unit-bounded increments.
Submodularity follows from complementing the arguments of rank
and subtracting a modular function. A singleton value is one
exactly when the nominee has arrived.

A group whose nominee has not arrived has value zero by subadditivity.
In every other group cut the tree edges with dates in P. Within
any remaining component every pair has value one because its second
winner has yet to arrive, by the path minimum property. The component
therefore has value one. Starting with any one row, every other row
has zero marginal already over that row. The number of components
is one plus the number of cuts. Sum over the groups by subadditivity
to bound f(B) = r(P) by m(P).

Subtract |U₂ ∩ P|. At every missed winner there is an unused extra
copy, necessarily strictly cheaper. Both totals end at q − |U₂|.
This proves the matching. Equivalently m(P) − r(P) counts unmatched
copies at that prefix. Even many simultaneous splits may have
already paid for winners by the next weight cut.

## Consequences

* With no repeated date the pair algorithm gives the entire optimum.
  With k extra copies, contract U₂ and solve a residual of **rank k**.
  With empty prediction [key repair](../general/KEY_SEAL.md) gives expected
  O(n + k H log₂³(2H)) comparisons overall, H = 1 + log* n.
  This is linear for k = O(n/(H log₂³(2H))).
  More elementarily there is a deterministic residual solve with
  O(n log₂(2+k)) comparisons by merging bases of adjacent blocks of
  size k, after sorting each block. Keep each basis sorted and discard
  the rest, since a restriction loser stays a loser on extension.
  Each merge processes at most 2k labels, and there are fewer than
  n/k merges for k positive. The original pair search is randomised.
* If the mean multiplicity q/|U₂| is bounded by a constant, the
  pair search certifies a constant fraction of rank. On the
  [two-basis instances](PARTIAL_STEP.md) this is already a sufficient
  progress step. The condition can fail, for instance in uniform
  matroids.
* For binary representations one can use just the augmented zero-row
  tree of [four-row search](XOR_FOUR.md). The q identity columns
  ensure q+1 distinct rows. At a prefix P each uncut component has
  identical rows on P, and one contains the zero row. Hence the
  column rank on P is at most the number of cuts. Here multiplicity
  is exactly the number of simultaneous binary splits. This gives
  the same proof without grouping by singleton nominee.

This is a prefix bound, not a statement that the same edge witnesses
a particular later winner, or that the ordered matching is free.
