# A single matching controls every release

[Two-sided samples](PROFILE_BUDGET.md) contain an independent
thinning of the original error intervals, possibly stretched.
Completing the sample on one side pays its entire rank rectangle
count out of the decrease in the original count.

[Imperfect projections](../projections/PROFILE_DISTANCE.md) cost one interval
exception per missing winner. A two-copy scan proves the bound
simultaneously for all upward closed interval families, even those
chosen after seeing the merged basis.

Fix a strict cheap-first order, an arbitrary reference basis B and
the minimum basis G. The [rank profile](RANK_PROFILE.md) pairs each
wrong row b in B − G with a distinct missing winner x in G − B.
Draw the closed interval [x,b] in the true order. Write I(B) for
these intervals. The matching is only for analysis. A pair need
not be an exchange at B.

**Thinning theorem.** Release any S ⊆ B, forcing R = B − S into the
basis and optimising the rest. Write A for the lifted answer. Then

* the right endpoints of I(A) are exactly the old right endpoints
  outside S,
* for every surviving right endpoint the new interval is contained
  in its own old interval.

This holds simultaneously for every S with the **same** old matching.
The dual operation restricts to any superset of B and optimises
there. It keeps exactly the old left endpoints in the restriction's
complement and moves their right endpoints weakly to the left.

**Merge theorem.** Given any collection of candidate bases, optimise
on their union. The remaining intervals inject into those of *each*
candidate by containment, preserving left endpoints. Optimising with
their intersection forced has the same property preserving right
endpoints. No independence or agreement of the candidate matchings
is required.

## Why an endpoint can only move inwards

For any b in B, let E be the rows of B strictly cheaper than b.
Its partner is the first label at which b is spanned by E together
with the cheap prefix so far. Count b itself if necessary. Indeed,
the difference of the two rectangle counts immediately after and
before releasing row b in the rank profile is

    1 + r(E ∪ X) − r(E ∪ X ∪ {b}),

for X the current outsider prefix. Before b arrives all cheaper
rows in the global prefix are already in E. The difference first
turns one at the improving partner, or stays zero until b if b
is a true winner. Thus for every cheap prefix P ending before b,
the interval has begun exactly when b is spanned by E ∪ P.

Write F = A − R. These free winners are genuine winners, since
contracting R only adds constraints to the greedy rank tests.
Hence A − G = R − G. For b in R − G consider a prefix P before
its old partner. Then b raises rank over E ∪ P. It also raises
rank over D ∪ P for D the members of R cheaper than b.

Now add **all** of F to D ∪ P. Those in P do nothing. Every later
member of F raised rank even over R, P and all preceding choices.
It therefore raises rank over the current set both with b and
without b. Their rank difference remains one throughout. Since
the cheaper rows of A lie in D ∪ F, the new partner has not
arrived by P either. This proves thinning.

The same argument shows one may contract F when continuing with
basis R. Indeed the members of F dearer than b are independent in
sequence over R and every label cheaper than b, so adding them to
the new span test changes nothing. **Keep the released rows that
lost in the projection available as outsiders.** In the uniform
rank-two matroid on 1 < 2 < 3 with B = {2,3}, releasing 2 selects
1 over the forced 3. The remaining error changes from [1,3] to
[2,3]. Deleting 2 would destroy the answer.

Duality reverses the order and interchanges rows with outsiders.
The rectangular counts transpose by the dual rank formula, so the
improving intervals are the very same intervals with roles reversed.
This proves the restriction statement. Apply it to each candidate
with the common union as restriction to prove the first merge rule.
Use the original rule with the common intersection for the second.

## What overlap buys

Take any family of release sets S_i. Compute their free winners F_i,
then optimise once on B ∪ ⋃ F_i, obtaining C. This ground set contains
every lifted projection. For **each** surviving interval [x,b] in C
and each i there is a distinct row b_i outside S_i such that

    [x,b] ⊆ [x,b_i] in the lifted projection
          ⊆ [old partner of b_i, b_i] in B.

Distinctness is across surviving intervals at fixed i. The row b_i
can depend on i. This is stronger than comparing counts at one
threshold at a time.

Let w be any nonnegative score on intervals, nondecreasing under
inclusion. Denote its sum on a basis by W. If every erroneous row
is released with frequency at least p under some distribution on
the family, averaging these injections gives

    W(C) ≤ (1−p) W(B).

The inequality holds for all these scores simultaneously. For a
partition into m colours take p = 1/m. In particular one update

* removes at least ⌈|B − G|/m⌉ errors,
* gains at least ⌈d(P)/m⌉ at **every** cheap prefix with deficit
  d(P) = r(P) − |B ∩ P|, by scoring intervals crossing its boundary,
* achieves the same proportional reduction for intervals containing
  any one of a given set of subintervals, counting an interval once
  even if it contains several.

For a single independent rate-p release there is an additional
distributional guarantee. All these scores on the residual are
bounded simultaneously by the corresponding sums on one independent
rate-(1−p) thinning of the old intervals. At a fixed prefix the
remaining deficit is dominated by Binomial(d(P),1−p). Different
prefixes share coins. There is no independence assertion about
the new endpoints. The coupling composes even when switching
polarity after seeing the results, with fresh independent coins
at the specified rate on the current side.

## Comparison cost and limits

One release of s rows has rank s after contraction. By
[ordinary prediction repair](../repair/REPAIR_FRONTIER.md) with the empty
prediction and [FLOOD](../general/FLOOD.md), it costs expected

    O(n + s L log₂(2L)),    L = H log₂²(2H),    H = 1 + log* n.

For the merge after computing the family, let u = |(⋃ F_i) − B|.
The dual of the restriction has rank u. The same bound with u
instead of s pays for the merge. Thus when overlap makes u small,
merging can be cheap even with very many projections. All u added
labels are true winners, and the u displaced rows are true losers
because restriction preserves B ∩ G. The projections themselves
still have to be computed. For [random colours](../projections/LOCAL_RELEASE.md)
the available reduction above its colour threshold charges linear
expected overhead plus small ordinary solves of total size at most
twice the rank.

This does not prove linear optimisation. For example in a uniform
matroid with B the expensive half and m equal colours, every free
answer is the same cheapest |B|/m labels. The 1/m guarantee for
membership is then exact. The independent thinning result on a
single projection controls even a tiny prefix deficit in expectation,
while the deterministic merge pays for a whole family to get a
simultaneous proportional bound.

## Checks

[ProfileThinning.lean](../../LinearMatroid/ProfileThinning.lean) proves
the scan decomposition and the rank implication at every cut,
including independence of the expensive selected elements after
contraction. The identification with the profile, duality, injections
and cost estimates are written proofs.

[Direct checks](../../scripts/check_profile_thinning.py) enumerate every release
and complementary merge on 7,680 ordered binary examples and 1,000
Vámos cases. All 77,440 releases and merges passed. Of 44,984
surviving intervals, 13,070 shortened strictly. In 8,461 releases
a released row temporarily lost despite being a global winner.
The tests compute profiles by rank queries and use known orders.
They check the statements, not the comparison bounds.
