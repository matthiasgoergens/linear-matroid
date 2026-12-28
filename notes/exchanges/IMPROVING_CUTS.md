# Splitting at a reference basis using only improving exchanges

[Robust disagreement matching](ROBUST_CELLS.md) tolerates k deleted
vertices at a cost of at most 3k pairs when one order puts its basis
first. A shared random cut also handles arbitrary low-connectivity
partitions. Lean checks the sampling argument.

[Sharing a cover across a tree](../prediction/SWITCH_COVER.md) charges repeated
violations once per constant-sign run. A single ordinary cover
suffices for an arbitrary sequence of feasible unordered swaps
retired immediately after each batch.

[Two extremal releases](EXCHANGE_BOUNDARY.md) give certified decisions
through every larger block, with at most the crossing matching number
of undecided labels.

[Finding an explicit cover](../certificates/PIVOT_COVER.md) costs expected O(n)
comparisons and gives expected size at most twice the crossing matching number.

[Active comparison spans](../batches/ACTIVE_SPAN.md#application-to-any-reference-basis)
recover all improving components in expected linear comparisons and
preserve them after any fixed constant number of vertex deletions.

Fix any basis B, any partition into blocks A, and the actual strict
cheap-to-expensive order. An improving edge joins b in B to x outside
B if x is cheaper than b and B−b+x is a basis. Keep only edges whose
ends belong to different blocks. Let c be the size of a minimum vertex
cover of these crossing edges, equivalently the maximum matching size
by bipartite matching duality.

**Theorem.** In each block solve the minimum basis problem on

    N_A = (M / (B − A)) restricted to A.

Write H for the union of the answers and G for the true optimum. Then

    |H| = |G|,             |H − G| ≤ c.

The caller needs no information about which exchanges improve or
which labels cover them. With c = 0 this gives an exact direct sum
of ordinary minors even if most exchanges cross the partition. In
particular it works on the components of the improving graph. With
c > 0 the prediction H can be dependent. [Prediction repair](../repair/PREDICT.md)
accepts exactly this kind of output.

For example, on a balanced uniform matroid take any basis B and pair
each insider with a distinct outsider. Suppose the pairs appear in
order, insider first in each. There are many improving edges between
pairs, and the pair answers can indeed be wrong. In contrast take
the [staircase](../sampling/HYBRID_STAIR.md) with the same ordered pairs and one
basis element per level, in **either** within-pair order. Every
exchange replacing an insider with a member of a different pair
goes to a later level, so the pair answers are exact. No order among
the levels has to be learnt in the latter case.

## One direction is enough to certify a block

Suppose no improving edge goes from an insider of A to an outsider
external to A. Let z win in the local problem. Set U equal to B − A
together with the cheaper labels of A. The local test says z raises
rank over U.

Every globally cheaper label y is spanned by U. For an external
outsider, each member b of its fundamental circuit other than y
is either outside A or cheaper than y, since otherwise b could
improve by exchanging with y. The other cases are immediate. Thus
z raises rank over all its global predecessors and wins globally.
The local rank is |B ∩ A|, proving equality by counting when this
works in every block. The one-sided condition itself can be tested
for all blocks by one [set minima](../../THEORY.md#verification-and-sampling)
batch on the external neighbours of each b, plus a scan.

## Why one covered label costs at most one mistake

Compare M to the direct sum N of the block minors. Both have basis
B. Force the labels of a crossing cover C to agree with B in both
problems, contracting C ∩ B and deleting C − B. The remaining exchanges
at the induced basis are exactly the old ones with those endpoints
removed, by the definition of a minor. Taking the local minors after
these fixings gives the same result as fixing inside the block minors,
since contractions of disjoint subsets of B commute and external
outsiders are deleted anyway. By the zero-crossing case the two
forced solutions agree. Call their common lift F.

For either unforced answer Z in {G,H} we have

    |Z △ F| ≤ 2 |C ∩ (Z △ F)|.

First delete the prescribed outsiders. Every surviving old winner
remains, so the number of new winners is at most the number of deleted
winners. Now contract the prescribed insiders. Every winner on the
remaining ground was a winner just before contraction. Hence F − Z
contains at most the deleted winner count plus the number of prescribed
insiders missing from Z. Both answers have equal size.

Outside C, therefore, the two differences from F together cost at
most the sum of their sizes **inside** C. On C a label changed by
both solutions cancels in G △ H. Whether it changes once or twice,
its total charge is at most two. Thus |G △ H| ≤ 2|C| as claimed.
This is tight even for wrong choices in disjoint parallel pairs
split across singleton blocks.

## Choosing among many decompositions

Given L pairs (basis, partition), take one independent p-sample and
sort it. For each option compute the maximum matching size in its
crossing improvement graph induced on the sample. This needs no
further comparisons. Choose a minimum score and solve only its blocks.

Let c₀ be the smallest full cover size, and c the full cover size of
the chosen option. Then

    E |H − G| ≤ E c ≤ 2 (p c₀ ln 2 + ln L) / p².               (1)

For each fixed option of cover size d, its sampled score s dominates
Binomial(d,p²) by considering a fixed maximum matching. Conversely
its score is at most the number of sampled vertices of a fixed minimum
cover, of mean pd. Thus E exp(p² d/2 − s ln 2) ≤ 1. Sum over all
options and apply Jensen to the selected term, using E s_selected ≤
p c₀. This is the [shared sample argument](../sampling/SHARED_SAMPLE.md) with a
different score. No simultaneous independence between options is used.

Taking p of order 1/log n with a sufficiently large constant gives
any fixed positive expected error fraction when

    c₀ = O(n/log n),       ln L = O(n/log² n).

For small n where p would exceed one, sort and solve the original
problem. The sample costs expected linear comparisons. We still
pay to solve the selected blocks. In particular, if such menus with
uniformly linear block solvers are available on every minor, the
general linear bound follows by prediction and repair. A single
option may stand for exponentially many possible local answers.
Generating sufficiently good menus remains open.

## Proof scope

[Lean](../../LinearMatroid/ImprovingCuts.lean) proves one-sided lifting from
the spanning support hypothesis, the forced-change inequality from
the greedy tests and deletion rank bound, and cancellation. The minor
identification, matching duality application and averaging are written
proofs. [Enumeration](../../scripts/check_improving_cuts.py) checks 401,860 binary
cases, including 1,995 dependent predictions. For represented matroids
[ordered matrix completion](../layouts/ORDERED_MATRIX.md) extends the comparison
to arbitrary reference matrices.
