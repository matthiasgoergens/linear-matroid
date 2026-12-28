# Predict a residual without reconstructing earlier blocks

[Earlier reports](CROSSING_REPORT.md) can shorten paths even when
they concern a different block, or a cheaper label.

**Theorem.** Let F_k be a path on k vertices plus a hub joined to
each path vertex. On any n-element matroid with no M(F_k) minor,
an always correct algorithm uses

    O(k n H log₂(2H)) expected comparisons,    H = 1 + log* n,

on every weight order. Here k ≥ 2. There is no representability
assumption. All other computation is free. For fixed k this saves
one logarithmic factor over [the general bound](../general/FLOOD.md).

The fan also occurs in [Obstructions for bounded branch-depth in
matroids](https://arxiv.org/abs/2003.13975). We use no decomposition
theorem. The proof only needs short paths in the hidden exchange
graph. It leaves open linear comparisons even under this exclusion.

## 1. Certifying an upper bound on a block's date

Run [rollback](ROLLBACK.md) with the same hidden blocks. A closed
vertex has date s equal to its trigger's position on the sorted
anchor chain. Every winner adjacent to a closed outsider z has
date at most z's, and at least one has equal date. A residual is
an ordinary nonanchor outsider retiring at threshold u with

    slot(z) < s_z < u.

We want the hidden decoder to predict this rare pretest just
before it happens. [Deadline connectivity](DEADLINE.md) required
all preceding winner sets. Instead give the decoder two masks.

* Retain a set W of closed winners.
* Mark a set M of closed outsiders. For each mark specify whether
  it is a residual and give a nonnegative token k_z strictly less
  than its number of retained neighbours **in its own block**.
  Require the sum of tokens to be at most the node size.

The decoder sees the true local basis and trigger header as before.
It need not know any other dates or the blocks of the retained
winners. At a batch for a marked residual with proposed threshold u,
start with retained neighbours of triggers of date strictly below u.
Also include retained neighbours of marked residuals that retired
earlier at thresholds **at most** u. All these winners have date
strictly below u.

Whenever a marked z has at most k_z retained neighbours still
outside the set, add them all. At least one own-block neighbour
must already be inside. Thus z itself has date below u, as do all
the added winners. This induction works even through crossing edges.
At saturation, if the rule for the queried residual is enabled,
force a yes to slot < u−1. Otherwise use the public reply law.
Only residuals get weight predictions. For instance, a geometric
exception can propagate a date without satisfying slot < date.

The decoder observes the proposed threshold before the answer.
It never sees a future retirement and can force at most once on
each row, since the forced yes retires it. Eligibility at the
**least** qualifying threshold makes the pretest probability less
than δ, exactly as in rollback.

## 2. A certificate from a union of paths

Choose any subset of residuals to predict. In each block take
the union of paths inside the block from its trigger to the chosen
residuals. Retain only the winners on those paths and mark only
their nontrigger outsiders. Write P for the number of targets.
Take a rooted spanning tree of the union and visit its outsiders
in increasing tree depth, starting at the trigger. Each visited
outsider covers all its incident retained winners in this block.
Give each mark the number newly covered by it. Its parent winner
is already covered, proving the strict token inequality. The sum
of tokens is at most |W|. We may prune nontarget leaves first,
so |M| ≤ P + |W| by counting tree children.

At a target's retirement, all triggers through its block have
date below u. Induct through those blocks in order. Every retained
neighbour of a visited outsider in a strictly earlier block is
already covered, by the induction hypothesis. Its remaining
neighbours are all internal. The tree visit is therefore legal
under the token rules, and saturation covers the selected winners.
In particular the target rule is enabled. This proof uses only
trigger seeds. Earlier residual seeds can shorten other certificates.

Not a single bit naming a path edge, a parent, or an attachment
to a trigger is required. Many paths can share vertices.

## 3. Comparison accounting

Use c = ⌈log₂(16H)⌉ and δ = 2^(−bc), initially b = 2^20.
The [interval simulator](INTERVAL_CLIENT.md) costs O(bmc) in
expectation at size m. Retain the final retrospective search
with reward exponent 2^32 c. Use letters P,W,M also for expected
total counts over the traversal. With D residuals, J changed basis
bits, R unresolved final forecasts and T geometric errors and skips,
the [two likelihood calculations](ROLLBACK.md#predict-precisely-the-residuals)
give

    b P ≤ 8n + J + W + 3M,
    2^32 R ≤ 8n + J + 2D,    J ≤ 2(R+T),    2^24 T ≤ n.

Indeed the causal account uses two masks at rate p = 2^(−c),
one geometric token of mass p(1−p)^k per mark and one flag per
mark. Positive charges are at most c(W+3M). The two mask defaults,
token tails and patch defaults cost at most 8pV ≤ 2n over volume
V ≤ 4Hn. This leaves room for the initial basis and headers as in
[the sweep](TRIGGER_SWEEP.md#4-charge-a-miss-to-information-or-to-a-jump).
The advice can depend on the entire input. On the true branch
every forced answer is correct and each target saves at least bc
bits, so the public likelihood argument applies. The retrospective
account still uses its own original advice.

For arbitrary matroids, failure of the repair test R+T ≤ n/2^16
requires W+3M > 500000 D whenever P ≥ D/2. For instance, take
all targets at distance at most 200000 edges from their trigger
inside their block. Then W ≤ 100000 P and M ≤ W+P. Hence **more
than half the residuals by expected count must be farther away**
on a failing traversal. The numerical distance is adjustable by
changing b.

More generally if every target path uses at most K winners, choose
all residuals and b = 2^20 + 4K. Now P = D, W ≤ KD, M ≤ D+W.
The first inequality absorbs the paths and the displayed system
implies R+T ≤ n/2^16. The prediction has the right size and expected
Hamming error at most n/2^15.

## 4. Why excluding a fan suffices

An induced path in a fundamental graph beginning and ending with
basis vertices and containing k basis vertices gives an M(F_k)
minor. Contract off-path basis elements and delete off-path
outsiders. This preserves the induced fundamental graph by lifting
exchanges. In the resulting basis b₁,…,b_k the other elements eᵢ
have fundamental circuits {bᵢ,eᵢ,bᵢ₊₁}.

Here is why these triangles determine the whole matroid. The last
spoke b_k is a coloop after deleting the last rim e_{k−1}, since
all remaining outsiders are spanned by the earlier spokes. A circuit
involving either last element therefore uses both (for the rim,
use that it is outside the span of the earlier spokes by its
fundamental circuit). Against any set S of earlier elements, the
pair raises rank by one if b_{k−1} is spanned by S and two otherwise.
Indeed adjoining the pair gives the same closure as adjoining b_k
and b_{k−1}, by the triangle. Either singleton raises rank by one.
Induction from one spoke determines every rank, and the fan with
its spoke basis has exactly these triangles.

Take the minor- and dual-closed class of matroids that are minors
of fan-excluding matroids or their duals. In a dual the fundamental
graph is unchanged with the sides exchanged. A shortest path in
a hidden block is induced in the full fundamental graph since the
block is induced. A trigger-to-residual path with more than k
winners contains an alternating subpath of 2k−1 vertices with
both ends on whichever side is the primal basis. This contradicts
the exclusion. Thus K = k works throughout prediction and repair.

For clarity, maximise distributional cost per label over this class
up to a finite size ceiling. Finite minimax gives a worst-order
solver at this rate on every child. Apply the prediction to a
maximising prior and [square repair](../repair/SQUARE_REPAIR.md) at rate
1/128. Expected total child size is at most 3n/128 by the
[repair calculation](../general/POSTERIOR_FLOOD.md#4-why-a-single-traversal-suffices-on-a-record).
All children are minors up to duality. Absorbing this fraction of
the maximum rate proves the theorem, since the prediction costs
O(k n H c) and the other repair work costs O(n) comparisons.
Zero-probability histories can always sort.

## Checks

[Lean](../../LinearMatroid/WitnessClock.lean) proves token soundness,
propagation under arbitrary rule order, seed and pretest bounds,
and the scaled error inequalities. The path construction, fan
minor argument and information-theoretic analysis are written
proofs. [Finite checks](../../scripts/check_witness_clock.py) test selective
paths, intervening thresholds and the two seed conventions on
random ordered graphs and a crossing example.
