# Reuse the sample across retries

[Independent depth limits](BATCH_CAPS.md) remove the growing loss factor. For arbitrary matroids we can screen menus by O(n/log n) actual outsider wins in expected linear comparisons.

There is another way around the growing retry weights in
[reinsertion](BATCH_INSERTION.md). Use **one nested sequence of
samples for the entire execution**. The local calculation then
works at any retry index, with arbitrary losing contractions and
recursive approximate covers. A dependence between different
calls remains. We can isolate it as a count of distinct labels
in discarded parts of the recursion.

## Algorithm and accounting

Use [whole batches](BATCH_REBUILD.md#geometric-retries) with
q = 1/32 and retry probability ρ = 1/65. Draw public nested arrays
V₀ ⊇ … ⊇ V_J by independent q-thinning at each level. V₀ denotes
the original outsiders for a fixed plan, with blanks allowed in
the public array. Every call at depth j uses V_j. Every trial of
that call solves the **same** V_{j+1} with its current contraction.
Children have fresh retry coins. Scan V_j except for labels already
contracted. Contract the failed batch on retry. On stop return all
the call's batches plus the final child's seeds. At depth J return
the exact outsider winners as usual.

A useful invariant is that all hits at depth j belong to
V_j − V_{j+1}, since the child covers V_{j+1}. In particular no
ancestor contraction removes a label from a new call's array.
The ordinary coverage and winner descent arguments are unchanged.

Fix a genuine plan before drawing the stack. Write d for its initial
outsider count. A call is retained if each of its ancestors used it
in the stopping trial, including the root by convention. All trials
within a retained call contribute their failed batches to the answer.
Let S_j be the expected sum of their sizes at depth j, and B_j the
corresponding expected number of current winners in those batches.
The calculation with the retry coin gives

    Σ_{j<J} B_j ≤ d/ρ.

Indeed each trial pays its winner decrease with probability ρ and
the chosen path never increases the count. An ancestor's decision
to retain a call is independent of the execution inside the call.

## Promotion

For j+1 < J fix a label y of height j, meaning y ∈ V_j − V_{j+1}.
Suppose y fails in trial i of the retained depth-j call. Increase
its height to j+1, keeping all other heights and the entire public
retry tree fixed. The height probabilities are q^j(1−q) and
q^(j+1)(1−q). The change costs exactly a factor 1/q in expectation,
regardless of the indices of the trials.

Compare the executions in chronological order. Until the first
new failure the only new tests are those of y at depth j+1.
Depth j+2 and deeper see identical labels, and the procedures
ignore blanks. A passing test has no side effects. Hence the first
change must be an extra failure of y at depth j+1. It must occur
by the end of trial i's child. Otherwise that child would return
the same cover, which missed y in the original execution and must
cover it after promotion.

If the first change is in **that child**, y wins at the changed
trial. Indeed over the parent contraction the old child output K
covers V_{j+1} but misses y. It includes the contractions made
during the earlier retries of this child. If y lost with them
contracted, substitute K and the cheaper rows for every cheaper
active outsider. That would cover y. This is the
[local reinsertion proof](BATCH_INSERTION.md#inserting-one-label)
without any need to force exclusions in successive samples.

## Exactly what remains to pay

Define R_j on the promoted distribution as the expected count of
distinct height-(j+1) labels with all the following properties.

* Reducing their height individually by one would make them fail
  on the retained depth-j call.
* This reduction also changes the contraction **at entry** to that
  retained call. That contraction comes from ancestor retries.
* They never fail as current winners inside the retained depth-(j+1)
  call.

Changing the entry contraction requires a difference in an earlier
discarded subtree. The converse can fail since a changed child
answer may leave every ancestor batch untouched. This is a
quantity for analysis. The algorithm does not run any
counterfactuals. In particular R₀ = 0. Then

    S_j ≤ 32 B_{j+1} + S_{j+1}/2 + 32 R_j.                      (1)

To see this, count each promoted label once. Charge any occurrence
as a winning failure in the retained child to B_{j+1}. If this charge
is unavailable and the entry contraction changes, count the label
in R_j. Otherwise restart the comparison of executions at entry to
the retained depth-j call. All inputs there agree except for the
promotion below it. The first change from that point must be in a
discarded child. Otherwise it would
be trial i's child and the local winner argument applies. In fact
even a direct change in a discarded child may be counted here.

The expected total sizes of all depth-(j+1) batches in these
discarded children, counting just their own trials, is exactly
ρ/(1−ρ) times the corresponding retained total S_{j+1}. For
each reached parent trial the decision comes after that child
finishes and is independent of its entire bill. The stack may be
fully shared. This proves (1) since 32ρ/(1−ρ) = 1/2 and the only
remaining labels are counted by R_j.

Thus arbitrarily many retries **within the same parent** are
affordable. The earlier independent-sample proof instead had an
exponential weight in the retry index. Here the outstanding issue
is interference from calls discarded higher up the tree.

## The comparison bound survives the change

Even conditioned on the retry tree, the total hits in any one
depth-j call are bounded by the number of unsampled outsiders
that win individually against T and V_{j+1} over the **initial**
contraction. Indeed the actual child covers V_{j+1} with its
current contraction. A failure therefore wins on individual
insertion, and removing the additional contractions preserves
that win. Within a call the failed labels are disjoint.

The expected size of this common list is at most d/q. Conditional
on V_j, scan in price order and expose membership in V_{j+1}
only for outsiders escaping the earlier sampled span with cheaper
rows. Each exposed head wins in the sample and there are at most
d. The expected tails are (1−q)/q times the expected heads.
The argument bounds all calls simultaneously without conditioning
on their private contractions. In particular S_{J−1} ≤ d/q.

Summing (1) and adding at most d terminal seeds gives

    E returned size ≤ d + 2d/q + 64d/ρ + 64 Σ_{j+1<J} R_j.       (2)

For the shared comparison learner use the
[original schedule estimates](BATCH_REBUILD.md#sharing-the-work).
The independent public coin tree has at most 2^j calls at depth j
in expectation, independent of the stack. Each call's discounted
expected hits are at most 4^(−j)d/q by the common list above.
Visits and cutoff sums use the same array marginals and trial
counts as before or smaller ones. Sort only V_J's public array
with the release sample. Thus Σ R_j = O(d) uniformly on benchmark
plans would suffice for the constant-overhead menu result. We
have no such bound yet. Even the common-list estimate only gives
O(Jd) when summed over all depths.

[Lean](../../LinearMatroid/BatchStack.lean) checks the direct
winner and last-test implications, height odds and coefficient
arithmetic. The coupling, schedule and total bound are written
arguments. [Checks](../../scripts/check_batch_stack.py) replay
promotions on fixed bounded trees with random binary inputs.
