# Rebuild a prefix after contracting a newly elected outsider

[Contracting whole batches](BATCH_REBUILD.md) removes the fixed winner bound with a slowly growing loss factor.

The [discounted record scan](RECORD_SCAN.md) used one pointer per
parallel class. Here a new label can depend on several old ones.
When a test fails we need not work out which representative to
evict. **Contract the new label, rebuild on the earlier part of
the scan, and forget the old representatives.**

This works for any fixed bound on the number of outsider winners
per group, with no restriction on how many different directions,
rows or prices the group involves. The recursive calls for different
plans can ask quite different questions. Scheduling them together
is the main cost issue.

## Result before sampling

Minimise with strict prices. Put ℓ = ceil(log₂(2n)). Give a menu of
at most exp(D n/ℓ) pairs consisting of a reference basis B and a
partition of the outsiders E−B into groups. With hindsight choose
one pair and any X ⊆ B. In M/(B−X) run greedy on X plus **one**
group G at a time. Write d_G for the number of winners in G.

**Theorem.** For any fixed k,C,D and ε > 0, in expected O(n) weight
comparisons on each input we can certify a subset of the true optimum
of expected size at least

    max eligible |X| − εn,

where eligibility means

    every d_G ≤ k,       Σ_G d_G ≤ C n/ℓ.                      (1)

Use zero for an empty maximum. The menu is fixed before sampling,
possibly by earlier comparisons charged separately. The algorithm
need not know the successful pair, X, the local counts, any winning
gaps or a bound on the sum of the groups' row supports. Structural
work can be exponential. Constants depend on the fixed parameters.

For comparison, [guessing gaps](RELEASE_GAPS.md#a-full-instance-consequence)
could allow many winners per gap but needed control of the supports
to encode the dates. Here even a linear number of rows can take part
in every group. Within a group we can tolerate arbitrary dependencies.

## The local problem

Allow a fixed contraction C₀, a list T of sorted rows, and a set
G of outsiders spanned by T over C₀. Write P(y) for rows cheaper
than y. For V ⊆ G define d(V) by greedy on T ∪ V over C₀, counting
only winners in V. It is nondecreasing in V since the total rank is
fixed and adding competitors cannot revive losing rows.

A seed set H covers V when every y in V belongs to

    cl(C₀ ∪ H ∪ P(y)).

Membership costs at most one comparison against T. Find the shortest
row prefix spanning y with C₀ and H, then test whether y beats its
last row. A zero-length prefix needs no query. We call an escape
from this span a hit. The seeds need not be cheap.

Suppose H covers V and the next label y hits. Every cheaper member
of V was already spanned by C₀, H and rows cheaper than y, so
**y wins on T ∪ V ∪ {y}**. This holds even if the scan is far from
price order. Contract y in addition to C₀. Greedy on T ∪ V now
keeps exactly the other winners. Indeed the old winner set less y
is independent after contraction and the old losers stay spanned.
In particular the new count is d(V+y)−1. Any seed set for this
child covers V+y in the parent after putting y back with the seeds.
The contraction holds only inside this rebuild. We do not assert
that y remains a winner when the stream resumes.

## One public schedule

Pad the n labels with blanks to a power of two N < 2n (N = 1
is allowed). A call has a public array of N/2^j labels and a
remaining integer budget b ≤ k. Each state has private disjoint
groups on this array, with separate contractions and sorted rows.
On a genuine path each active group has at most b outsider winners.
For b = 0 use empty seeds. For a singleton array use the one test
and keep the label if it hits. Otherwise use a fresh uniform
permutation of this array, shared by all groups and states. Set
L_j = A+j for a positive integer constant A.

1. Recurse on the first half at (j+1,b) for initial seeds.
2. Continue through the second half in this call's order. In each
   group pause at its first hit y. Rebuild its processed prefix
   before y with y contracted, using budget b−1. Replace the seeds
   by the child's seeds plus y. Resume just after y. Allow at most
   L_j such rebuilds per group.
3. After the allowance runs out, append every further hit as an
   extra seed, keeping all previous seeds. Call these hits overflow.

In step 2 the first pauses of all groups are found by **one** scan
of the second half. A group skips all remaining tests on this scan
after pausing. Make one child call at (j,b−1) on the **whole**
array with each pausing group's earlier labels active privately.
The child permutes the public array afresh, using blanks elsewhere.
Restore the parent's order on return. Another scan finds the second
pauses, ignoring positions through each group's previous pause, and
so on. Finished groups stay inactive. A final scan handles step 3.
Use the entire fixed schedule even for paths that make wrong guesses.
Every position of every scan asks at most one threshold per state.

By induction, final seeds cover the input group. Their number is
at most its actual local winner count plus all overflow in its call
tree. This follows after each rebuild from the drop of one, after
each ordinary append by charging one overflow, and between hits by
monotonicity of d. At singleton calls a hit is a winner, with no
overflow. Calls on an empty group need no action.

## Why the overflow can be made arbitrarily small

Fix the price order and one genuine plan before drawing the schedules.
In a call of length l ≥ 2, let Z count positions in the second half
where the arriving member of a given group wins against earlier
members of that group and the rows. Every hit is such an arrival,
irrespective of outcomes in recursive calls.

Expose the permutation backwards. With the unordered first i labels
given and the suffix known, at most k of those i labels are eligible
winners, and the last is uniform. Thus conditional on the call inputs,

    E[2^Z] ≤ ∏_{i=l/2+1}^l (1+k/i) ≤ exp(k).

This uses successive conditional expectations, without assuming
independent hits. The expected overflow of that group in this call
is at most E[(Z−L_j)₊] ≤ exp(k) 2^(−A−j). Only groups with a positive
original local count can contribute anywhere, by monotonicity and
the drop on contraction. Denote their number by g.

At scale j there are at most

    P_j = (k+1)(j+k+1)^k (A+j)^k

scheduled calls. A path has j half steps and at most k rebuild steps,
with at most A+j choices of rebuild index each. Thus P_j bounds the
number even when different states activate different calls. Each
call's input is fixed before its fresh shuffle. Expected **total**
overflow is at most

    g exp(k) Σ_{j≥0} P_j 2^(−A−j).

For fixed k the coefficient tends to zero with A, since the polynomial
in A is dominated by 2^A. For g = O(m) this costs as little as desired
relative to m. Counts include wasted work on seeds later discarded.

## Sharing all the comparisons

Use m = pn, p = K/ℓ, with the [release screen](RELEASE_SCREEN.md)
conventions for small inputs and overflow. Initial plan count is
exp(O(m)). Assume the benchmark has g = O(m). At **every visit**
at scale j use the [discounted learner](RECORD_SCAN.md#a-comparison-budget-for-random-records)
with

    w_j = 2^(−floor(j/2)),     τ_j = p/w_j.

This includes all replays, ignoring blanks. There are at most A+j+1
scans per call besides its child calls. Hence the total number of
visits is O(n) and the sum of their cutoffs is bounded by

    pN Σ_{j≥0} P_j (A+j+1) 2^(−j+floor(j/2)) = O(m).

Within a nonsingleton call all its direct hits per group together
are bounded by Z, with mean at most k. A singleton costs at most
one hit per active group. Expected discounted hits along the
genuine benchmark path therefore cost at most

    g (k+1) Σ_{j≥0} P_j w_j = O(m).

Run **one** weight account over the whole schedule. Freeze paths
exceeding a sufficiently large constant times m discounted hits.
Markov makes the probability of losing the fixed benchmark as small
as desired. The record scan's potential proof uses only the cutoff
sum, this cap and w_j τ_j = p. Thus even across all recursive calls
there are O(n) comparisons and O(m) skipped tests on each path, with
both answers retained at skips. Freezing bounds the work of false
guesses too. The child computations are deterministic given their
public permutations and the individual state's replies. No simulator
needs to predict another state's arrival times. There is no charge
for guessing names of evicted labels or for enumerating a subset
of all the discarded seeds.

## Validation and transfer

After sampling, allow exp(O(m)) plans with T ⊆ S ∩ B, contraction
B−T and arbitrary outsider partitions. Use zero on sample overflow.
Take V* to be the maximum positive part of

    |T| − Σ_G d_G

over plans with all local counts at most k, now measured on this
release. The best positive plan has g ≤ |T| ≤ 2m. Use its genuine
path for the expectation bounds, conditional on the sample. All
plans use the same sorted S. The union of the final seeds covers
all outsiders, since giving a group other seeds preserves coverage.
The seed count is at most Σ_G d_G plus total overflow.

Run [ordinary validation](RELEASE_GAPS.md#simultaneous-learning-and-validation)
with a fresh account on the exp(O(m)) surviving paths. Deduct the
seed count, validation hits and final skips from |T|, retiring for
zero at nonpositive score. This is valid on every path and no new
hit occurs on the genuine path. By choosing A, the discounted cap
and validation tolerance in that order, expected best score is at
least E[V*]−ηm for any fixed η > 0. The [same-sample estimate](RELEASE_SCREEN.md#cashing-out)
therefore gives E[V*]/p−εn expected certified winners after adjusting
constants. Only the selected reference needs an exact release solve.

For (1) take T = X ∩ S for the best original pair and X. Each group's
local outsider winners can only disappear under the extra contractions.
So E[V*] ≥ p|X|−Cn/ℓ−o(m), the last term allowing for sample overflow.
Take K sufficiently large and reserve part of ε for C/K.

## A way to recognise useful partitions

On a sampled plan guess the true winning rows W of the full release,
using at most 2m bits. Ignore the other rows and measure ranks of
outsider groups in Q/W, where Q = M/(B−T). Suppose a partition has
each such rank at most k. Use only W for threshold tests. W need
not span each outsider, so a missing spanning prefix is a free hit.
All W win against each group by restriction, and the number of
outsider winners equals the projected group rank. This remains true
of the W winners in every recursive subproblem since we contract
only current winners. Monotonicity of the local count holds even
without spanning, since total rank cannot decrease and row wins
cannot increase when adding outsiders. The validation still uses T.

In particular take the connected components of the outsider restriction
of Q/W if they have bounded rank. Their ranks sum to d, the exact
number of outsider wins. More generally one may minimise total group
rank over *all* bounded-rank partitions by free structural computation
for each W guess. This accommodates an arbitrarily large number of
different directions on each rank-two flat. Even if there are many
such flats before the last winning gap, the number of labels or
parallel classes on them does not enter the score.

The argument does not control one large component with no inexpensive
partition. In particular the schedule is polynomial in j only for
fixed k. A uniform comparison bound for growing k is open here.

[Lean](../../LinearMatroid/PrefixRebuild.lean) checks the hit implication,
the decrease in outsider count, reconstruction of coverage, monotonicity
under additional row contractions, and local moment and overflow
inequalities. The schedule, probability estimates and full reduction
are written proofs. [Checks](../../scripts/check_prefix_rebuild.py)
exercise the local recursion, discarded seeds and overflow on binary
instances. They do not implement the shared learner.
