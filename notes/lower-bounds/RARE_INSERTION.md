# The cost of choosing one order promise

Can we actually choose a single useful proposal, even if competing
proposals call for completely different algorithms? For chains and
interval orders we can, with a sharp accuracy tradeoff. This solves
a different task from [paying once per hidden packet](../pivots/PACKET_PRICE.md),
which can combine pieces of many proposals without ever choosing one.

Give a nonempty menu of at most 2^C strict partial orders on n labels.
The distance of P to the actual weight order is the fewest labels to
erase to make all remaining P-comparisons true. Use the transitive
closure **before** erasing. Let h be the smallest distance in the menu.

* For interval orders, deterministic O((n+C)/ε) comparisons suffice
  to choose one listed P and name at most h+εn labels whose removal
  leaves every required comparison certified. No h is supplied.
* More generally the cost is O((n log₂(2t)+C)/ε) if, after the
  benchmark deletions, the bipartite relation of the good proposal
  has induced matching number at most t, for a given t ≥ 1. Other
  proposals can be arbitrary. This version competes with every
  deletion set attaining the structural condition.
* **Sharpness.** Even with C ≤ n, h = 0 and each promise just one
  chain plus isolated labels, Ω(n/ε) comparisons can be necessary.
  This holds in expectation, even with expected distance as the
  only requirement, for ε down to order 1/log n. Sorting caps the
  bound at O(n log n). The menu can have a unique true entry and
  a common sorted chain supplied in advance.

On the same scale the lower bound also matches the cost of recovering
a certified chain containing almost all of each hidden sorted list.
Both results concern comparison costs. Preprocessing can be enormous.

## The upper bound

For each P and proposed deletion mask form a bipartite graph.
Each label has a source copy and a target copy. Include x → y when
x precedes y in P and neither was erased. Discard graphs with an
induced matching larger than t. For an interval order the source
neighbourhoods are nested by increasing right endpoint of the
representing intervals, hence t = 1 suffices.

Here is why every true graph admits a short description of prices.
Use the actual order on the 2n copies, with a label's target just
before its source. Copy comparisons are free or one original comparison.
Write r for one-based position. For every nonisolated target y take
the latest adjacent source f(y). The multiplicities of outputs of
f cost O(n) bits in unary and specify f uniquely. Every other choice
from the same neighbourhoods would strictly decrease the sum of
the chosen ranks, which the multiplicities fix.

On the nonisolated targets draw i → j for distinct i,j if f(i) is
adjacent to j. Its independence number is at most t. Indeed on an
independent set the f(i) are distinct and give an induced matching.
Use the intervals

    [r(f(i)), r(i)−1].

Each arrow guarantees that the first interval's left endpoint is
at most the second's right endpoint. The [weak precedence code](../prices/CIRCUIT_PRICES.md#1-intervals-with-weak-precedence-constraints)
chooses one price per interval in O(n log₂(2t)) bits. Briefly, take
a remaining minimum right endpoint, give that price also to all its
in-neighbours, and remove the group. The prices are nondecreasing.
A pivot of indegree d costs O(d+1+log₂(2t)) bits to name since
at most t(2d+1) remaining vertices have indegree at most d.

Give each source the minimum price of its neighbours. Ignore isolated
vertices. Thus r(x) ≤ p(x) ≤ p(y) < r(y) on every required edge.
Include the proposal index, deletion mask and price description in
one public menu. Run the deterministic [price chain](../prices/PRICE_CHAIN.md#1-insert-only-at-forecast-slots)
on the copies with accuracy ε/2. Its insertion and final probes
certify every such edge outside εn exceptional copies, simultaneously
for every true entry. This part of that proof uses just the price
inequalities. A certified comparison between copies of distinct
labels entails the original comparison.

Search for a listed order requiring the fewest additional label
deletions from scratch to make every surviving edge certified.
Use the comparison closure on the full ground. A benchmark erasure
set plus the originals of its exceptional copies witnesses the bound.
The chosen proposal and the deletion set are both public.

For the [hidden subsequence](HIDDEN_CHAIN.md) task there is an even
simpler deterministic bound. Encode the absolute ranks of the listed
labels by a subset of [n] in n bits. Use these ranks as price
forecasts in the insertion pass alone, with blanks elsewhere.
For every genuinely sorted list its forecast slot is exact on
every listed arrival. Thus the **same** certified output chain misses
at most εn members of every such list in O((n+C)/ε) comparisons.
This is simultaneous even across completions of the transcript.

## Why this matters for arbitrary matroids

Associate a comparison algorithm to each P. It must solve the
given matroid on every linear extension of P. It can compare across
packets or exploit interactions between labels. Run the algorithm
for the selected proposal on a virtual extension agreeing with the
real order outside the named deletion set Z. The [order repair
simulation](../repair/ORDER_REPAIR.md#simulate-a-legal-comparison-oracle)
uses one batch of predecessor maxima, costing expected O(n), then
at most one real comparison per virtual comparison. At most |Z|
basis winners change. Indeed restrict both orders to the common
survivors. Both restricted sets of original winners are contained
in the same restricted optimum. Equivalently use the inversion
matching, where every pair must meet Z.

Thus given such menus on every instance, C = O(n), bounded t,
expected linear extension solvers and E h ≤ n/32, choose ε = 1/32.
The predicted mask has expected Hamming error at most n/8.
[Thinned repair](../repair/THINNED_SQUARE.md) gives exact expected
linear comparisons. This also allows menus built with expected
linear preliminary comparisons. No algorithm has to be correct
for an order violating its own promise.

For an unrestricted menu this would settle the general conjecture.
List one promise per basis requiring its exchange edges to point
forward. Its extension solver just returns the basis. The missing
hypothesis is control of induced matchings. Even a direct sum of
pairs shows how large they can be. The lower bound below concerns
finding a promise, not the comparison cost of a fixed matroid.

## A hidden insertion per group

Take b ≥ 4, m = b 2^b and n = 3m. Give the algorithm the chain of
anchors

    a₁ < c₁ < a₂ < c₂ < … < aₘ < cₘ.

There are m more labels called rows. Assign them to the m bins by a
uniform random permutation. Group the bins publicly into s = m/b
groups of b. In each group mark one bin uniformly, independently of
the other groups and the permutation. Inside bin i, with row x, use

    x < aᵢ < cᵢ     if unmarked,
    aᵢ < x < cᵢ     if marked.

All labels precede the next bin. A proposal chooses one bin per
group and assigns distinct rows to the chosen bins. Insert each
assigned row between the two corresponding anchors. All other rows
are isolated. The number of proposals is at most (bm)^s, with

    log₂ L ≤ s(b + 2 log₂ b) ≤ n.

Exactly one proposal is true. Every wrong insertion creates an
inversion between its proposed row and one of its two named anchors.
These inversions are disjoint, so even erasing anchors cannot repair
two wrong insertions at once.

Suppose expected distance is at most s/4 = n/(12b). After the
algorithm returns, compare every proposed row to the first anchor
of its proposed bin. This costs s extra comparisons. We have now
directly compared at least 3s/4 marked bins to their own rows in
expectation. For the certified subsequence task the same conclusion
holds without extra comparisons. Missing at most s/4 labels of the
true list leaves at least 3s/4 intact marked pairs in expectation.
Each such pair is consecutive in the full order, so certification
requires its direct comparison. Here certification is by comparisons
and the supplied anchor chain, without assuming a true menu entry.

## How many bins must be touched?

Call a bin touched when its own row is compared with its first
anchor. All other comparisons, including row against row, are
independent of the marks once the permutation is fixed.

Fix the permutation, coins and all marks outside one group. Follow
the all-unmarked branch on this group until termination or until
all b bins have been touched. Suppose k distinct bins are touched
there. If the mark is the jth such bin the run touches at least j.
If it is absent it touches k. Hence

    Pr[hit] = k/b,
    E touches ≥ (k(k+1)/2 + (b−k)k)/b ≥ k/2.

We can assume finite trees by caching comparisons, with arbitrary
termination on impossible histories. Summing and averaging shows
that the expected total Q of distinct touched bins is at least
3m/8. This deals with fully adaptive search and stopping.

## Each touch identifies a row of the permutation

For the counting proof only, append to every comparison answer one
bit saying whether this was a comparison of a row with its own
first anchor. This is a binary prefix code using two bits per
comparison, conditional on the coins. The transcript identifies
Q distinct bin assignments, so at most (m−Q)! permutations remain.
For total comparison count T including the extra probes,

    2 E T ≥ E log₂(m!/(m−Q)!)
          ≥ E min(Q, floor(m/2)) · log₂(m/2).

The first inequality follows from the entropy of the uniform
permutation conditional on the coins and the support bound after
the augmented transcript. The last term is Ω(m log m), since
min(Q,floor(m/2)) ≥ Q/2 here. Subtracting s extra comparisons
does not affect the rate.

Thus for ε = 1/(12b) the lower bound is Ω(n/ε). Concatenate any
number of independent copies in public order and take the product
menu, joining the proposed chains in copy order. Cross-copy
comparisons reveal nothing. The same proof sums over copies, even
if errors are allocated unevenly. This also gives arbitrarily
large n at each fixed accuracy in the displayed sequence.

[Lean](../../LinearMatroid/RareInsertion.lean) verifies the bin
comparison identities, the forced deletion for an erroneous
insertion, the stopping sum and the factorial estimate. The entropy
argument, price reduction and algorithmic composition are written
proofs.

[Choosing one directed matching](PLANTED_LEVEL.md) refutes the
unrestricted version even for constant error. The menus in that
construction lack the universal coverage and pairwise conflicts
available for bases.
