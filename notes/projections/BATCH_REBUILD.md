# Contract the entire batch, including the losers

[Independent depth limits](BATCH_CAPS.md) remove the growing loss factor. For arbitrary matroids we can screen menus by O(n/log n) actual outsider wins in expected linear comparisons.

[Bounding the information in old batches](BATCH_MEMORY.md) removes another logarithm from the menu loss factor for arbitrary matroids.

[Reinserting a missed label](BATCH_INSERTION.md) charges failures to winners one level down and isolates a sufficient moment bound on retry indices.

[Compressing the failures](BATCH_COMPRESSION.md) preserves the guaranteed decrease and improves the loss factor under a local winner condition.

[Prefix rebuilding](PREFIX_REBUILD.md) handled a fixed number of
outsider wins in a group. Here we can put **all outsiders in one
group**. The price is a slowly growing factor on the number of
actual losses. It is independent of the projected rank, the number
of gaps, and the structure of the parallel classes.

## Result

Minimise in strict price order. Let ℓ = ceil(log₂(2n)),
J = ceil(log₂(2ℓ)) and F = 1 + log₂(J+1).
Use any menu of at most exp(Dn/ℓ) reference bases. For B in the
menu and X ⊆ B, contract B−X and run greedy on X and all outsiders.
Write d_B(X) for the number of outsider winners. With expected
O(n) weight comparisons on each input we can certify a subset of
the true optimum of expected size at least

    max { |X| : d_B(X) ≤ Cn/(ℓ F) } − εn.                      (1)

The constants C,D,ε > 0 are fixed. Preparation of the menu before
sampling is charged separately. Neither B nor X is supplied by
an adviser. As throughout, even exponential structural work is free.

This replaces the factor log₂(2ℓ) in [the earlier loss test](RELEASE_SCREEN.md#a-sufficient-condition-without-auxiliary-data)
by O(log₂ log₂(2ℓ)). The fixed local winner bound still gives a
better result where it applies. We do not know how to construct
a menu giving a linear maximum in (1) in general.

## A bound on the batch that depends on its true winners

Work over any fixed contraction, with sorted rows T spanning the
outsiders V. Write P(y) for the rows cheaper than y. Let G be the
outsider winners against T, d = |G|. Independently sample V at
rate q, obtaining S. Suppose a seed set H covers S, meaning

    y ∈ cl(H ∪ P(y)) for all y in S.

All closures include the fixed contraction. H can depend on the
sample, prices and further randomness. Test every outsider against
this **unchanging** H. Let L be the failed tests and b = |L ∩ G|.
At most one comparison is needed per test, against the final row
of the shortest sufficient prefix. For every integer t ≥ 0,

    E |L| ≤ (3/q) ((t+1) E b + 2^(−t) d).                     (2)

In particular the expected number of hits is O(d/q). We will also
need the tradeoff in (2) when b is small.

**Proof.** Fix any D ⊆ G before sampling and include G−D for free
in addition to S and T. Scan in price order, exposing a coin for
an outsider outside G−D only when it escapes the span of earlier
included elements. Unexposed coins on already spanned labels are
irrelevant. There are at most |D| exposed heads. Indeed all of
G−D win on this restriction, and the total outsider winner count
is at most d since losing rows cannot revive on adding outsiders.

Let Z_D count exposed tails. Multiply a running product by 1+q/2
on each such tail, by 1/2 on each exposed head. Its conditional
mean multiplier is at most one. Thus

    E (1+q/2)^Z_D ≤ 2^|D|.

Now set D = L ∩ G with hindsight. Every label in S or G−D is
covered. Consequently every y in L escapes the span of their
cheaper members together with P(y), by substitution. It is outside
S and is therefore an exposed tail for this D. In particular
|L| ≤ Z_D. Summing over the fixed subsets before taking logs gives

    E [(1+q/2)^|L| 2^(−(t+1)b)]
       ≤ Σ_{D⊆G} 2^(−t|D|) = (1+2^(−t))^d.

Use Jensen, ln(1+q/2) ≥ q/3 for q in [0,1], and ln 2 ≤ 1.
This proves (2) for positive q, including a sample-dependent
choice of H. The argument also works if the seed is a cover
only on the event of interest, setting L empty otherwise.

## Geometric retries

Here is one procedure on one state. It uses a public array of
labels, possibly including blanks, of which V is a private subset.
The same schedule will serve all states. Fix q = 1/32. At depth
J compute the exact outsider winners by sorting the remaining
public labels with the rows. They cover V by greedy.

At a shallower depth perform a trial.

1. Take a fresh q-sample of the public array. Recurse one level
   deeper to get seeds H covering the sampled outsiders.
2. Find L by a single scan of this call's array, with H fixed.
3. Flip a fair coin. On stop return L ∪ H. On retry contract
   **all** of L, remove it from V, and start another fresh trial
   at the same depth. Return L together with the retry's seeds.

The coin is independent of the trial. A retry discards H. All
returns cover their inputs. On stop all failures have been included,
and on retry a child's contraction just becomes part of its parent's
seeds. No test recognises which members of L are winners.

The residual outsider count d' satisfies d' ≤ d−b. Even a losing
outsider is safe to contract for this inequality. All old losers
still present remain spanned by the contraction and their cheaper
predecessors. The loss from contracting losers is in the size of L,
which we charge explicitly.

### Expected seed size

Set t = ceil(log₂(J+1)), a = 3(t+1)/q and δ = 3·2^(−t)/q.
Suppose a sample child returns at most f times its own outsider
count in expectation on every input, with f ≥ 2a. Its mean cost in
seeds is at most fd since the sample count is at most d. A call
one level up returns at most (f+2δ)d in expectation.

Indeed let R be the maximum ratio of expected returned size to d
at the current depth over inputs of bounded ground size with d > 0.
It is finite since the returned seeds are a subset of V, and d = 0
returns nothing by induction and the almost surely finite retries.
For a maximising instance, (2) gives

    R d ≤ a E b + δ d + fd/2 + R(d−E b)/2.

If R < 2a the claim already holds. Otherwise the b terms cancel
or help, giving R ≤ f+2δ. Equivalently one can use the
[local retry inequality](../../LinearMatroid/BatchRebuild.lean)
with an additive slack for the maximum. Starting at f = 2a at
depth J proves the root bound

    E |returned seeds| ≤ (2a + 2Jδ)d = O(F d).                  (3)

This is where the shared coin matters. We pay for an expected two
trials at each call, however small a residual error is needed.
There is no cap on the local number of outsider winners.

## Sharing the work

Use the [release sample](RELEASE_SCREEN.md#release-and-amplify-on-the-same-sample)
at rate p = K/ℓ with m = pn and the usual overflow conventions.
The sorted sample supplies every state's row thresholds. Try all
T ⊆ B intersected with this sample (equivalently all subsets of
the sampled rows of B), contracting B−T. There are exp(O(m))
initial states. Choose all arrays, trial coins and sample coins
publicly, independently of the input. Each retry keeps its parent's
array. Different states can have different contractions and active
sets, but all use the same trial tree. Nothing in the local procedure
needs to see future coins.

At level j the expected number of calls is 2^j, with an expected
2^(j+1) trials for j < J. A call array has mean size n q^j,
independently of its existence, since the retry coins determine
the shape. The expected sum of terminal array sizes is n(2q)^J
≤ n/ℓ. Sort their union **once** with the release sample, in
expected O(n) comparisons. A union of overlapping arrays is allowed.

For each nonterminal trial scan, use the [discounted learner](RECORD_SCAN.md#a-comparison-budget-for-random-records)
at weight w_j = 4^(−j) and cutoff τ_j = p/w_j. Its visits are
the public array positions, with blanks allowed. Each state keeps
its private set of failed labels. There are O(n) expected visits
and expected cutoff sum at most

    2pn Σ_{j<J} (8q)^j = O(m).

Fix a benchmark state given the release sample and prices, before
the fresh tree. In every subcall its local outsider count is at
most the original d by restriction and contraction. By (2) at
t = 0, conditional on reaching a fresh trial its expected hit
count is at most 6d/q. The expected discounted hits on its genuine
path are at most

    (12d/q) Σ_{j<J} (2/4)^j = O(d).

Here the benchmark follows a single local execution, independent
of the learner's decisions to probe or branch. This argument
includes the work on children whose answers are later discarded.

Abort training if the public cutoff sum exceeds a large constant
times m. Retire paths after a large constant times m discounted
hits, keeping their weights frozen. Markov makes the probability
of losing the benchmark arbitrarily small since d ≤ 2m. For the
remaining schedules, the discounted proof gives O(n) comparisons
and O(m) skips per path using one weight account over all trials.
In detail, if v is the mass resolved by successful probes at a
visit, the total multiplier is at most exp(3τ_j−w_j v/2).
The lower bound from the hit cap gives Σ w_j v = O(m), and
each successful probe contributes at least w_j τ_j = p. A skip
branches both ways, doubling the weight of each child, so no path
can have more than O(m) skips. Thus the final menu still has size
exp(O(m)). The expected bound includes terminal sorting on aborted
schedules. Only genuine paths need the seed size bound.

## Transfer to actual winners

For fixed B,X attaining (1) use T = X intersected with the release
sample. Its d is at most d_B(X) by contraction. Average (3) over
the sample. Its expected seed cost on nonoverflow samples is at
most O(F d_B(X)) = O(Cn/ℓ). Its expected row count is at least
p|X|−o(m) there. An aborted benchmark costs at most 2m in score
on that event, so tune the caps for at most ηm expected loss.

Run the [ordinary validation scan](RELEASE_GAPS.md#simultaneous-learning-and-validation)
on the final states, separately limiting the number of validation
skips to ηm. Deduct seeds, validation hits and these skips from
|T|, allowing abstention. This lower bound is sound on every path,
and a genuine path has no validation hits. The best expected score
is therefore at least p|X|−O(Cn/ℓ)−2ηm−o(m).
[Cash out](RELEASE_SCREEN.md#cashing-out) only the selected reference,
taking η small and K large enough for (1).

## Why the batch estimate has a remainder

One cannot replace (2) by E |L| ≤ constant · E b even with the
exact sample optimum as H. Use unit rows e₁,…,eₖ,z, with outsiders
xᵢ = z+eᵢ over the binary field. Put all e rows first, then the
outsiders, then z. There is one outsider winner. Any sampled
outsider suffices to cover all of them. On the empty sample all k
fail, and only one wins. Thus E |L| / E b = k. The failed labels
are even independent before contracting the cheap rows. This is
a limitation of paying for the entire batch. A single seed suffices
here and the [pointer scan](RECORD_SCAN.md) finds one.

[Lean](../../LinearMatroid/BatchRebuild.lean) checks the contraction
count, restoration, local exposure implication via the prefix lemma,
coin inequality and retry arithmetic. The moment summation, sampling
schedule and comparison analysis are written proofs.
[Tests](../../scripts/check_batch_rebuild.py) enumerate all sample
outcomes and sample seed subsets for small binary instances and
exercise fixed and geometric retries. They do not simulate the
shared comparison learner.
