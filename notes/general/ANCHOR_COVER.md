# Remove the height cost by sampling a larger cover

For the [signed change problem](CHANGE_COVER.md), a cover of size m
lets us work on m keys and ask at most 2m final comparisons. But the
number of artificial orders used in that reduction can be as large
as n, even when the outside labels form a single sorted chain.

**Theorem.** Allow the algorithm to bring O(m) outside labels into
the cover. For arbitrary prior comparisons and m positive, the
signed difference of the two greedy answers can be recovered exactly
in expected

    O(m H log₂(2H+x) log₂(2+x)),    H = 1 + log* m,    x = n/m

comparisons on every input. Another bound is
O(m log₂(2+log₂(m+1)) + m log₂(2+x)). One can use the better of
these and sorting the original cover in O(m log₂(2m)). The sampling
algorithm compares O(m) distinct labels in expectation. Its last
round involves at most 12m comparisons on every run. For m = 0 the difference is fixed.

In particular m = O(n/(Hₙ log₂²(2Hₙ))) suffices for linear cost,
where Hₙ = 1 + log* n. To see this, use Hₙ in both logs and note
that the product of the logarithms divided by x is decreasing for
all sufficiently large x, uniformly in Hₙ.

The original cover need only meet adjacent swaps changing the
**difference**. Thus if a cheap solver handles a proxy N and the
residual comparison order gives such a cover for M versus N, we
can recover M exactly. No hypothesis on minors is needed. We have
no construction of a suitable proxy on every matroid.

## 1. A chain only matters while all its members are free to move

Retain the original transitive comparison order P throughout.
For a current core W containing the given cover let C be its
complement. Number the core by actual increasing weight and put

    l(z) = index of the last core predecessor of z, default 0,
    r(z) = index of the first core successor of z, default |W|+1.

A gap j counts earlier core labels. Outside z is available for
placement in the gaps l(z) ≤ j < r(z). Only endpoint **names**,
including the sentinels, need be learned. At any given time we use
[batched set extrema](../../THEORY.md#verification-and-sampling)
for this, comparing only core keys. Comparisons obtained by the
algorithm need not be added to P.

Write y →ₜ z if a chain of t strict P steps within C goes from
y to z. Allow all comparable steps, including shortcuts. At t = 0
this means equality. We will ensure, for D polynomial in x, that

    y →ᴰ z    implies    r(y) ≤ l(z).                          (1)

Since both endpoints are nondecreasing along a chain, this says
there are no D+1 outside chain members simultaneously eligible in
one gap. A path may have arbitrarily many consecutive outside
Hasse edges even when (1) holds with D small.

## 2. Find the extra core labels

Add a uniform sample of m labels drawn without replacement from
all n labels to the original cover. Keep overlaps. Let

    k = ceil(x ln(2x)),      D = 2k+1.

Form a bipartite graph with one row per outside y and one column
per outside z. An edge is possible when y →ᴰ z. It is active
exactly when r(y) > l(z). We want a cover of the active edges.

**Few disjoint failures.** Mark a row if the first k strict
P-successors of y in true weight order escape the sample. Mark a
column if the last k strict P-predecessors of z escape it. Ignore
a test with fewer than k candidates. The marked labels need never
be identified. The expected number of marks is at most

    2n (1−k/n)^m ≤ 2n exp(−k/x) ≤ m

when k ≤ n, and zero for k > n. The samples in these tests are
the original draws, and the tested sets are fixed before the draw.

Every active edge has a mark. Otherwise among the 2k internal
chain labels the kth bounds the first sampled successor from
above, and the next bounds the last sampled predecessor from
below. Hence the former sample precedes the latter in true order,
contrary to activity. In particular the maximum active matching
size has expectation at most m.

**Public extraction.** Use the [private fallback](../certificates/STABLE_MATCHING.md#what-a-leaf-must-do)
on all rows at once. A real column z has the key l(z). Each row
has a private column at r(y), usable only there. Real columns can
serve precisely their possible neighbours. Break equal keys with
private columns before real ones. Compute the minimum basis of
this transversal matroid. Match it to the rows in any feasible
way. Every assigned real column is strictly cheaper than its row's
private fallback, since otherwise replacing it would improve the
basis. Two unmatched endpoints cannot share an active edge since
that real column could replace the private fallback too. Thus the
real assignments give an actual maximal matching.

If its size exceeds 2m, retry with a fresh sample. Otherwise add
both endpoints of every matched edge to W and recompute endpoints.
At least half the trials succeed by Markov. In a successful trial
|W| ≤ 6m. Every remaining D-step chain was already present and its
endpoints were uncovered by the matching endpoints, so its old
owners were correctly ordered. Enlarging the core can only move
the first successor earlier and the last predecessor later. This
proves (1), with the new numbering.

## 3. Slide the deadlines

For z in C define a series of owner keys

    aₜ(z) = max({l(z)} ∪ {r(y) : y →ₜ z}),     0 ≤ t ≤ D.

Compute all of them by a single batch of maxima after the endpoint
batch. No sequential propagation through t levels is required.
They start at r(z) and end at l(z) by (1). They decrease weakly
with t, since dropping the first step of a chain can only increase
the starting r. For y < z in C we also have

    aₜ(y) ≤ aₜ₊₁(z) ≤ aₜ(z).                                 (2)

Append z to any chain ending at y, and use l(y) ≤ l(z).

For each t < D produce an artificial order on the core keys.
Assign z to key aₜ(z). Place it immediately **after** that key
if it equals l(z), and immediately **before** otherwise. Use
topological ties. This respects all core constraints since
l(z) ≤ aₜ(z) ≤ r(z). Relation (2) respects outside constraints,
including ties since a predecessor placed after the shared key
forces the successor after it too.

Solve both input matroids in all these orders simultaneously
with public occurrence ties. The first order is the all-late
order. For each outside z, order t is responsible for exactly
the gaps

    aₜ₊₁(z) ≤ j < aₜ(z).

The prefix through all labels at key j excludes z and makes z
available. Indeed (2) places every outside predecessor in that
prefix. The core predecessors are there too. Hence the signed
marginal is exactly the desired d_z(j), by
[cover locality](CHANGE_COVER.md#1-at-most-two-events-per-core-label).

In each of the two bases obtain a threshold at z. For a winner
take aₜ(z). For a loser take the maximum of aₜ₊₁(z) and the owner
keys of its fundamental support. This lies in the closed window
because support members precede the loser. All these maxima take
one more batch. Call the two results bₜ and cₜ respectively.
As in the cover proof, prefix winners span the prefix, giving

    d_z(j) = Σₜ ( [j < bₜ] − [j < cₜ] )     for l(z) ≤ j < r(z).

In the unique responsible window this is the fundamental-support
test. Outside that window the two indicators agree. This includes
empty windows and is why the lower clipping is needed.

Collect +1 at each bₜ and −1 at each cₜ. **Sum equal names before
asking any questions.** Discard zeros and the two endpoint names
l(z),r(z). What remains is precisely the signed events of the
[original decoder](CHANGE_COVER.md#3-correct-both-sides). There
are at most two per core label, even at window boundaries.
Ask those comparisons in parallel and correct the all-late answer.

## 4. Cost

Each trial and the final solve use O(1) batches on O(m) distinct
keys with O(nD) occurrences or extrema requests. A set maximum can
use the ordinary shared extrema bound, without expanding incidence
lists into charged occurrences. The fallback matroid has O(n)
elements. The D pairs of artificial solves have total rank O(nD)
and are one direct sum on the same keys. With zero count forecast,
[combined passes](../repair/HYBRID_PASSES.md) give the first rate
since D = O(x log(2+x)). Alternatively use
[gap forecasting](GAP_FORECAST.md) with the aggregate counts,
whose code length is O(m log₂(2+nD/m)) by stars and bars.
The counts determine all the individual answers by
[the common-order argument](../repair/COUNT_REPAIR.md#from-counts-to-answers).
The same estimate for extrema follows from the ordinary expected
batch bound. Every trial has the same uniform expected cost bound,
and the retry count has geometric tails.

## 5. Why not insist on the original cover?

Take m unrestricted core keys and m outside labels c₁,…,cₘ in a
known chain. Compare the uniform matroids of ranks m and m−1.
Their signed difference picks precisely the mth cheapest label.
The core is a change cover because no two chain labels can swap.

Consider an exact algorithm which first compares only core keys,
then specifies one final batch. For any core permutation still
possible, if w is its ith key, the batch must compare w against
c_{m+1−i}. Indeed interleave the two lists to make this pair
consecutive at positions m,m+1. Swapping the pair gives the other
answer and changes no other comparison. This applies even if the
batch includes more core comparisons.

Under a uniform random core permutation, let T count preliminary
comparisons and Q count final cross comparisons. Fix the private
coins. At a preliminary leaf with q such comparisons each key has
at most its queried degree many possible ranks. Thus at most
(q/m)^m permutations remain by the arithmetic-geometric mean.
Prefix coding the preliminary path and then giving the permutation
within its leaf gives, by entropy and Jensen,

    E T + m log₂(E Q/m) ≥ log₂(m!).

The argument averages over the coins as well. Both bills depend
only on the core order. In particular O(m) expected final tests
force Ω(m log m) preliminary comparisons. Ordinary selection
solves the problem in linear comparisons without the restriction.

## Checks

[Lean](../../LinearMatroid/AnchorCover.lean) verifies endpoint
separation arithmetic, monotone schedules, the chain recurrence
and addition of clipped windows. [ChangeCover](../../LinearMatroid/ChangeCover.lean)
checks the two-event and correction identities. Sampling, matching,
the full reduction and the information lower bound are written
proofs. [Tests](../../scripts/check_anchor_cover.py) exercise
the sliding decoder on binary inputs and uniform ranks, using
explicit matching on reduced cutoffs, and enumerate the median
witnesses.
