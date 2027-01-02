# Matching winners to losers by rectangular ranks

[Sorted nomination paths](NOMINATION_CHAINS.md) give a cache without degree bounds and a sharp binary separation between membership and matching.

[Record highs](../projections/PROFILE_RECORDS.md) characterise distinct nominations after a hidden release and give a test using the number of bases lost in a price split.

[Learning only the new directions](../projections/GAP_FLAGS.md) uses the rank profile after contracting guessed winners and charges for inversions between gaps.

[Learning gaps in parallel](../projections/DATE_REPLAY.md) pays a rank increment per date during training and only the actual losses after replay.

[Stable pivot batches](STABLE_PIVOTS.md) are exactly the ideals of
a dependency order. Two projections test them without pairing up
the endpoints. A two-step update also packs local and remaining
error intervals together into the old profile.

[Thinning the rank profile](PROFILE_THINNING.md) couples every
release to one matching of errors. Merging m colour
projections removes at least a 1/m fraction of every prefix deficit
simultaneously, even when the answers overlap.

Fix any reference basis B. Order the outsiders X from cheap to expensive
and the rows B from expensive to cheap. These orders are for analysis.
Let Xᵢ and Yⱼ be the first i outsiders and first j rows respectively.

**Theorem.** There is a unique partial matching between outsiders and
rows whose count in each rectangle Xᵢ × Yⱼ is

    g(i,j) = r((B − Yⱼ) ∪ Xᵢ) − |B − Yⱼ|.

The optimum is obtained by swapping precisely the matched pairs with
outsider cheaper than row. Write h for the longest chain of strictly
nested weight intervals among these improving matched pairs. We can
find the optimum in expected O(n(1+h)) comparisons without learning
the matching outside the improving pairs. In t rounds we can instead
settle a batch of improving pairs that reduces **every** positive
prefix deficit by at least t or to zero, whichever comes first.

This works for abstract matroids. The matching is the analogue of
the rank profile matrix in basis coordinates. A matching edge need
not even be a feasible exchange at the original basis.

## Reading the answer from a matching we never sort

For each new outsider the increment in g is zero or one. It starts at
zero when j = 0 and is nondecreasing as j grows, by diminishing returns.
Place a dot at its first one, if any. This recovers all rectangle sums
by telescoping and proves uniqueness. Each row is used at most once
since g at the full outsider prefix increases by at most one per row.

For a global cheap prefix L take Xᵢ = X ∩ L and Yⱼ = B − L. Then

    r(L) − |B ∩ L| = g(i,j).

A dot contributes exactly while its outsider has appeared and its row
has not. Hence swapping all improving dots gives the greedy prefix
counts at every position. Successive differences prove equality of the
sets, including feasibility. This also shows that h is at most the
maximum prefix deficit k, since nested improving intervals share a cut.
The converse fails. For q parallel pairs take one row in each, put all
outsiders first and all rows last, each part in the same pair order.
Then k = q and h = 1.

## One round

On the current minor, each row points to its cheapest exchangeable
outsider, if any. Each outsider points to its dearest exchangeable row,
if any. Compute the two lists by [set extrema](../../THEORY.md#verification-and-sampling)
in expected linear comparisons. Compare the endpoints of each reciprocal
pair, retaining those that improve. Record each retained outsider as a
winner and its row as a loser. Contract the former and delete the latter.
The remaining rows are the new reference basis. If no pair is retained,
return the remaining rows.

**Which dots are found?** Every nonzero rectangle contains an exchange
by the fundamental circuit test. Conversely an exchange in the
rectangle gives positive rank there. Thus every coordinatewise minimal
dot is a reciprocal exchange. Indeed the rectangle ending there has no
exchange in any strictly smaller anchored rectangle, so the exchange
must be at the corner. All cheaper outsiders and dearer rows have
already been considered within this rectangle.

Every reciprocal exchange x,b is itself a dot. Before x, all outsiders
lie in the hyperplane spanned by B − b, since none can replace b.
When b has been released the new outsider x therefore raises rank.
Before b is released the rows retained include the entire support of
x, since b is its dearest exchangeable row. Hence the first one in
the increment occurs exactly at b. A reciprocal dot can have other
dots northwest of it.

## Why eliminating the pairs works

First pivot just one reciprocal pair x,b, contracting x and deleting b.
The new rectangle table is the old matching with exactly this dot
removed. To see this, compare corresponding prefixes before and after
skipping the two labels. Let A consist of the old outsider prefix and
retained rows with both x,b omitted. The new numerator rank before
subtracting the retained row count is r(A+x)−1.

* When b is retained in the old table, A includes every other row of
  the support of x. Over A either of b,x spans the other, so the old
  rank is r(A+x) whether x was present or absent. The old retained row
  count is one higher, giving unchanged g.
* When b is released but x is absent, A lies in the hyperplane above.
  Thus r(A+x)−1 = r(A), again giving unchanged g.
* When b is released and x present, g drops by one.

This proves the claim by uniqueness, including rectangles where
different old prefix choices become the same new prefix.

The other reciprocal pairs stay reciprocal. An adjacency i,j between
remaining labels can change only if i could replace b and x could
replace j before the pivot. Indeed if i could not replace b its old
fundamental circuit is unchanged at the swapped basis. Apply the same
argument in the dual for the other necessary edge. Contracting the new
basis member and deleting the old one preserves remaining exchanges.

For another reciprocal pair u,v, loss of its edge would require u,b and
x,v, forcing both x cheaper than u and u cheaper than x. A newly
cheaper competitor i at v would require x no dearer than i and u no
dearer than x, impossible. The reversed argument excludes a new dearer
competitor at u. Thus a round can pivot in any order without additional
comparisons. Each recorded decision is correct by the matching formula.

## Progress and limits

Every predecessor of an improving dot is improving. Each round removes
at least all minimal improving dots, so h rounds suffice, plus one
check. In every rectangle of positive count belonging to a global
threshold at least one dot disappears. Consequently stopping after t
rounds and lifting the remaining reference gives the stated simultaneous
prefix improvement. The discarded endpoints already have their final
memberships. This refines [prefix repair](../repair/PREFIX_REPAIR.md) with a
nesting bound and differs from [projection batching](../projections/BATCH_REPAIR.md)
which can pay less than t scans when the union is small.

The bound can still be quadratic. On the balanced uniform matroid with
all outsiders cheaper the matching pairs the ith cheapest outsider with
the ith dearest row and only one pair is reciprocal per round. Even
listing the improving matching here sorts the outsiders if the row
order is supplied. An eventual linear algorithm has to be able to
process such batches without returning their individual partners.

[RankProfile.lean](../../LinearMatroid/RankProfile.lean) verifies increment
monotonicity, the rectangle update from its two rank conditions,
parallelism over enlarged sets and persistence from the adjacency
change rule. The matching construction and comparison analysis are
written proofs. [scripts/check_rank_profile.py](../../scripts/check_rank_profile.py) checks
all rectangle sums before and after each pivot, the greedy answer and
the round bound on 7,680 ordered binary cases and 1,000 Vámos cases.
