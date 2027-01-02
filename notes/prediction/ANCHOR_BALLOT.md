# One random anchor gives a linear cost tournament

[Cluster prediction](CLUSTER_TEST.md) replaces the weight of a single candidate by the total mass near the optimum.

Let G be the minimum basis on n labels with strict prices. Distances
are exchanges, so e(A,G) = |A−G|. Only weight comparisons are charged.

**Prediction.** If one of L listed bases is within k of G, we can
return a listed basis within 25k with probability at least 0.95 on
each input, using O(L(k+1)) comparisons in the worst case. Even the
additive n term disappears. The [earlier tournament](DUEL_BATCH.md)
gives a smaller radius and never loses the promise, at higher cost.

**Exact optimisation.** Give the listed bases A_i arbitrary positive
public rational weights π_i summing to one. Put H = 1+log* n,
F = ceil(H log₂(2H)) and P = F ceil(log₂(2F)), for n ≥ 2.
One Las Vegas algorithm, given no radii, returns G in expected

    O(n + min_i [ (1+e(A_i,G)) (1/π_i + P) ])

comparisons on each order. For a uniform list and best error k this
is O(n + L(k+1) + Pk). In particular lists of length at least P with
L(k+1) = O(n) now suffice for exact linear comparisons. The weights
and list may depend on earlier observations. The bound is conditional
on them and excludes their construction. No list covering all inputs
at this cost is known.

## 1. Certify one loss without sorting

Compare two proposed bases A,B at distance d. Contract their intersection
and delete everything outside their union. By [local completion](LOCAL_LIST.md)
neither error increases. In this minor M write the disjoint bases
as Y ∪ Z and X respectively, with m prescribed anchors Y, 1 ≤ m ≤ d.
Put U = M/Z and V = M*/Z. Both have rank m and basis Y.

In the true forward greedy scan of U the number of losing anchors
is at most e(A,G). Indeed putting Z first can only help A. In the
true reverse scan of V the number is at most e(B,G) by complementing
in the dual. Every anchor loses at least one scan. Otherwise the
two wins persist if we move from contracting all of Z to putting Z
anywhere in a full order and its reverse. The resulting greedy bases
would not be complementary. See [two scans](ANCHOR_BARRIER.md).

Choose one anchor y uniformly. Compare the other m−1 anchors with it.
Start S with the cheaper anchors and T with the dearer ones.

    while y gains rank over S in U and over T in V:
        choose any x in X gaining rank over S in U and over T in V
        compare x with y
        if x is cheaper add x to S
        otherwise add x to T
    vote against A if y is spanned by S in U, otherwise against B

A vote certifies a real loss of y on its indicated scan, since we
used only true predecessors. If no x were available during the loop,
assign each remaining outsider to a side already spanning it. No
rank changes, so y still wins both scans. Putting S before y and
T after it contradicts complementarity as above. Each comparison
raises the sum of ranks by one. It starts at m−1 and while querying
is at most 2m−2. The entire ballot costs at most **2m−1** comparisons,
independent of d. No hidden label in Z is inspected.

Consequently the probability of voting against either particular
candidate is at most its error divided by m. We may choose any
anchors before drawing y. It matters that all possible y refer to
the same two scans. There is no claim that the certified losses for
different pivots are independent.

## 2. Protect one path through a tournament

At radius k duel only at distance greater than 4k. Use m = 4k+1
and take an odd majority of independent ballots, eliminating the
candidate voted against. If a particular participant is within k,
each ballot goes against it with probability at most 1/4. By Hoeffding,
O(j+1) ballots suffice for failure probability 2^{−j−8} at level j ≥ 0.
For example take the next odd integer above 8(j+8). For k = 0 the
single ballot is exact. Each trial uses fresh randomness.

Here is the [two-stage tournament](DUEL_BATCH.md#a-tournament-that-does-not-accumulate-error)
with confidence charged only on a distinguished candidate's path.

* At level j starting at zero take a maximal matching at distance
  greater than 4k among active entries. Duel the pairs at level j
  and advance the winners. Save one representative of the unmatched
  entries if any, then retire all unmatched entries.
* After b levels there is no active entry. Among the at most b saved
  representatives, repeatedly duel any pair farther than 20k apart
  at radius 5k and confidence level b. When no such pair remains
  return any survivor.

At most L/2^j entries reach level j, so b ≤ 1+floor(log₂ L).
The first stage costs O(L(k+1)) by summing (j+1)/2^j. The second
costs O((k+1)b²), within the same bound.

Fix one good entry. The probability of ever losing it in a duel
in the first stage is at most Σ_j 2^{−j−8} by conditioning on the
history. On retirement its saved representative is within 5k since
unmatched entries have pairwise distance at most 4k. The probability
of losing this representative in stage two is at most b 2^{−b−8}.
If it survives, the returned basis is within 25k. The proof does not
require every duel to be reliable simultaneously.

For any fixed positive η one may replace 4 by 2+η throughout the
distance rule, taking floor((2+η)k)+1 anchors. This yields radius
(3+η)²k with a constant depending on η, rounding the intermediate
radius down to an integer.

## 3. Different radii in one comparison budget

Give each entry its own integer allowance k_i ≥ 0. Group by rounding
max(1,k_i) up to a power r of eight. Run the preceding algorithm on
each group at its rounded radius. Fold the champions into one incumbent
in order of **increasing** r. At the first group just take the champion.
At every subsequent group:

* If the distance is at most 100r keep the incumbent.
* Otherwise duel at radius 25r, with confidence level equal to the
  number of groups still to come. Keep the winner.

For any fixed promised entry, its own champion is within 25r except
with probability below 0.02. When its turn comes, even a skipped
duel leaves an incumbent within 125r. At all later groups this is
within the protection radius since the next scale is at least 8r.
In particular the guarantee does not drift up to the largest scale.
The additional failure probability is at most Σ_j 2^{−j−8}. Thus
with probability at least 0.95 the answer is within 125r of G.

The group tournaments cost O(Σ_i (1+k_i)). The cost of combining
them is O(r_max) since the j-th scale from the end is at most
r_max/8^j. Empty groups need no calls.

## 4. Exact recovery without a radius promise

Try budgets T = n, 2n, 4n, … independently. Include entry i only
when 1/π_i + P ≤ T, and give it allowance

    k_i = floor(T / (1/π_i + P)).

Skip empty attempts. The allowances sum to at most T, and every
included allowance is positive. Apply the grouped tournament, then
run [rank and prediction repair](../repair/ROOT_REPAIR.md) on its
answer. Stop the repair after C T comparisons for a sufficiently
large absolute constant C. Return only a completed exact repair.

Once T reaches the displayed minimum in the theorem, a minimising
entry is included and within allowance. With probability at least
0.95 the prediction error is O(T/P). Conditional on such an answer
the repair, using fresh randomness, has expected cost O(n+T) since
its count error is twice exchange distance. Choose C so that Markov
bounds the conditional timeout probability by 0.1. Thus each such
attempt fails with probability less than 1/4 even given prior failures.
The doubling costs have a summable tail. Earlier attempts cost a
geometric sum and a completed repair is correct on every attempt.

## Checks

[Lean](../../LinearMatroid/AnchorBallot.lean) proves the comparison
tree bound for the outsider search from the opposite-scan exclusion
hypothesis, plus the scale admission and first-stage cost inequalities.
The matroid reductions, concentration and expected costs are on paper.
The [checker](../../scripts/check_anchor_ballot.py) tests every pivot
and predecessor mask on the rank tables from the earlier binary and
Vámos checks. It separately exercises the grouped tournament with
simulated successful protection and arbitrary replies outside the
promise. It does not implement the general repair solver.
