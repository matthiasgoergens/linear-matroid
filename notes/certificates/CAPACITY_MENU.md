# Choosing a reference basis while allowing two improvements per outsider

[The bounded comparison game](PAID_MENU.md) characterises both outcomes and permits hindsight choices among local certificates.

[Sampling both shores](FLOW_SCREEN.md) handles linear cover budgets on both shores under a matching spread condition.

[The third clock](THIRD_CLOCK.md) gives an additive majority margin
of exp(−d/2) per row of improving degree d. A binary tree construction
forces exponential loss for this margin in both orientations.

A list may contain a useful basis even when **every** listed basis
misses every winner on some large part of the input. Here we can
select a basis and produce a reduction to two spanning forests.
We pay for exceptional outsiders almost one for one.

Let ℓ = ⌈log₂(2n)⌉ for n ≥ 1. Fix B,C ≥ 0 and ε > 0. Give a nonempty
list of L ≤ exp(Bn/ℓ) bipartite proposal graphs on the same n keys.
The roles can vary by graph. An active edge means the column key
is cheaper than the row key, with fixed tie breaking. For graph i
define

    bᵢ = minimum number of columns of active degree above two
         after ignoring at most h = min(⌊Cn/ℓ⌋, ⌊εn⌋) rows.
    b = minᵢ bᵢ.

**Theorem.** In expected O(n) comparisons choose a listed graph
and delete vertices so every surviving column has active degree
at most two. The expected total number deleted is at most

    b + εn.

Feasibility is unconditional. The algorithm knows neither b nor the
exceptional sets. Constants may depend on B,C,ε. The list can be
prepared adaptively before the fresh coins. Bookkeeping can be
exponential.

Apply this to fundamental exchanges at listed bases of a matroid
of rank r. Contract the deleted rows A and temporarily remove the
deleted outsiders X. Solve the residual problem exactly by the
[two forests](../graphic/PREDECESSOR_FOREST.md) as in
[star deletion](STAR_DELETION.md#turning-a-deletion-into-progress-on-arbitrary-matroids).
Restoring X gives a list of possible winners in M/A with expected
[majority margin](MAJORITY_CORE.md) at least r−b−εn.
For example b ≤ (1−δ)r on the required dense minors suffices,
by taking ε small compared with δ and the density cutoff there.
For a single input one also gets a basis prediction missing at most
b+εn winners in expectation. Take the residual answer and pad it by
A. This is a basis by contraction. Its elements all win in the original restriction without X, except
possibly those in A, and restoring X costs at most |X| more.

[Hidden targets](HIDDEN_TARGETS.md) already gives a sufficient
condition for linear comparisons when some positive fraction of
targets have bounded cost. The additional conclusion here is a
quantitative deletion guarantee and an explicit residual problem
on the chosen basis. Finding a suitable list on every input is open.

## Sample the columns, probe the rows

Fix a small rational 0 < γ < min(ε/10, 1/10). Put k = ⌈Kn/ℓ⌉
with K a sufficiently large constant. Work for sufficiently large n,
so k ≤ n and 9k ≤ γn. Take K large enough that h ≤ γk and
B/K < γ². For smaller n sort everything and use the best deletion
in the definition. It costs at most b+h.

Draw k independent uniform labels with replacement and sort them.
For a trial budget g between zero and n, give each graph one initial
state for every mask of at most gk/n draw positions. A draw that
isn't a column of this graph has no incident edges. Each state can

* ignore up to h whole rows, and
* record up to two active edges separately at each unmasked draw.

Start with empty records and no ignored rows. Repeated draws have
separate records. For a row x consider all unmasked draws whose
columns propose an edge to x that hasn't been recorded at that draw.
Use the **cheapest** such column as threshold, or infinity if none
or if x is ignored. Nonrows also use infinity. The state tests positive
if its threshold is cheaper than x. One positive reply identifies
an actual edge and the draw holding it. Ties between draws are public.

Start states with equal weights of total one. Repeat T rounds.
Save the normalised distribution before drawing a fresh uniform x.
Order the states by increasing threshold. Repeatedly take the shortest
remaining prefix of mass at least τ, using the initial masses of
this round. Compare the last threshold in the prefix with x. On a
positive answer mark the prefix and continue on the suffix. Stop on
failure, infinity or remaining mass below τ. At most τ positive mass
is missed, by minimality of the failed prefix.

Replace **each marked state** by up to two children, each of weight
one quarter of its previous weight. One ignores x, the other records
the identified edge at its draw. Omit any child exceeding a capacity.
Unmarked states stay unchanged. Use any fixed tie rule throughout.
Return the graph of a state drawn from a uniformly chosen saved
distribution. Empty populations or a breached comparison cap count
as failed trials.

## Why a good graph can keep paying

Suppose a graph has at most gk/n sampled exceptional columns, counting
repetitions, after suppressing a fixed set H of at most h rows.
Mask those draws. Whenever marked, ignore x if it belongs to H,
otherwise record the edge. This path always exists. Off H each
retained draw has at most two active edges and we never record the
same edge twice at one draw.

Thus total weight stays at least exp(−P), where

    P = ln L + k ln 2 + (h+2k) ln 4.

One may use an integer upper bound of order k throughout. Marking
mass R reduces total weight by a factor at most 1−R/2. Hence
Σ R ≤ 2P and at most T+2P/τ comparisons suffice after sorting.
Use this cap even on trials with no promise.

## What a bad graph would expose

Let qᵢ be the minimum of 3a+c over deletions of a rows and c columns
making the column degrees at most two. Call i bad for this trial if

    qᵢ > g + 3γn + 9k.

For analysis only, scan the draws in order. At a column with three
fresh active neighbours, reserve any three such rows and count a hit.
Never reuse a reserved row. At any time there are at most 3k reserved
rows. After deleting them there must be more than g+3γn columns
of degree at least three, or deleting these columns would refute
badness. The conditional hit probability exceeds g/n+3γ.

Except with probability at most L exp(−2γ²k), every bad graph
has at least (g/n+2γ)k hits. This follows by coupling with independent
Bernoulli trials of the lower rate, applying Hoeffding and taking
a union bound. If the rate exceeds one there are no bad graphs.

On this event, **every live state of every bad graph**, at any
time, has at least γk positive rows. Masking loses at most gk/n
hits. Each retained triple still has an unrecorded edge. Its row
tests positive unless ignored, since the cheapest available column
is at least as favourable. The triples are disjoint, so ignoring
rows costs at most h more hits. There is no union bound over masks,
states or comparison histories.

Condition on such a sample supporting a good path. If the saved
distribution has bad mass u, the fresh uniform row yields expected
positive mass at least uγk/n. At most τ of this escapes marking.
Averaging over rounds bounds the probability of returning a bad
graph by

    n/(γk) · (2P/T + τ).

Take τ = γ²k/(2n) and T = ⌈4Pn/(γ²k)⌉. This gives at most γ with
O(n) comparisons, including the cap and the shared sort.

## No budget oracle

Try g = 0, γn, 2γn, … through n, including n. For each returned
graph run [star deletion](STAR_DELETION.md) with fresh coins and
additive error γn. Keep the smallest feasible output, with deleting
all columns as a fallback.

If b+γn > n the fallback suffices. Otherwise consider the first grid
point g ≥ b+γn. A fixed optimal graph and its hidden rows produce
at most gk/n exceptional draws except with probability exp(−2γ²k).
The two sample failure probabilities together are at most γ for
large n. Including the learner failure gives at most 2γ. On success
the expected deletion cost for this trial is at most

    g + 3γn + 9k + γn ≤ b + 7γn.

On failure the fallback costs at most n. This proves the claimed
bound for large n.

## Allow different initial deletions per candidate

An entry can name a basis together with preselected rows to contract
and outsiders to remove. Let pᵢ be their total size. Use its residual
graph and minimise pᵢ+bᵢ across the list. One obtains the same bound
with this new benchmark, counting the initial deletions too (assume
pᵢ+bᵢ ≤ n, as holds for disjoint initial and further deletions).
Keep the n original labels for sampling, using isolated vertices for
the initial deletions. In trial g exclude entries with pᵢ > g and
use mask budget (g−pᵢ)k/n for the others. Badness now means
pᵢ+qᵢ > g+3γn+9k. The conditional hit probability and the mask
budget both drop by pᵢ/n as fractions, so their gap is unchanged.
The best entry has exactly the same tail estimate. This permits a
linear number of preselected rows if their identities can be
specified by the choice of entry.

**Finite-size qualification.** Ignoring h rows in the benchmark
can itself cost more than εn for small n. This is why we capped h above.
Alternatively take h = ⌊Cn/ℓ⌋
and use the bound b+h+εn for every n. Sorting the finitely many
small inputs and exhaustive search then suffice.

## Checks

[Lean](../../LinearMatroid/CapacityMenu.lean) verifies the disjoint witness
count with arbitrary records, the fresh draw arithmetic, the weight
update and the averaging inequality. The probability tails, scan
implementation and reductions are written arguments.
Run `python3 -B scripts/check_capacity_menu.py` for exhaustive small graphs,
masks and edge records. Row capacity one tests the disjoint construction.
Higher capacities also check a variant subtracting one per intersecting
pair of sampled triples.
