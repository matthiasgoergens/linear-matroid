# Run different parts of the exchange graph on different clocks

[Moving bases between swaps](PIVOT_WINDOWS.md) tests canonical dots
inside a single strongly connected block by checking hyperplanes.

After deleting k labels from two reversed exchange graphs we want to
[match the disagreements](DOT_CELLS.md) by inversions connected in
both surviving graphs. We can now do the [promotion tests](BATCH_SPAN.md)
on different subsequences of the order simultaneously. The tests need
neither consecutive positions nor disjoint windows. A rank charge
applies to their **union**.

Here is a quick consequence. Work with the reduction below, and draw
the fundamental graph of A at its *second* basis Y. Group vertices
by rows and contract the strongly connected components of the directed
graph on rows. Call the resulting groups blocks.

* If the underlying undirected graph between blocks is c-colourable
  and each block has at most L runs of Y in its own Q subsequence,
  the matching loss is at most **k + 4cLk**. There is no bound on
  block sizes, the number of global runs or directed path lengths.
* A second bound only needs colouring among tests active at the same
  mark. With c colours there, the loss for positive k is at most
  **k + 4ck(1 + floor(log₂ k))**. This includes the
  [disjoint-pair theorem](PAIR_BUDGET.md) with c = 1.

These are structural matching guarantees for two orders. They do
not require or give a way to discover the two orders cheaply.

## The two projections of a block agree

Use the [common second basis reduction](ROW_WINDOW.md#a-common-second-basis).
After losing at most k of the d original pairs we have X and Y of
size n each. A selects X in P and Y in Q. B selects Y in Q. The
restriction R dominates the rank increments of both. Write N = R/Y
on X, of rank w ≤ k. We seek pairs x,y in the same row and column
with P(x) < P(y) and Q(y) < Q(x). At X in A every exchange across
rows goes forward in both orders. At Y in B every exchange across
columns goes forward in both orders.

At X, [zero crossing](IMPROVING_CUTS.md) computes the Q answer
row by row because all improving edges stay inside rows. Thus every
row has equal numbers from X and Y. Draw an arrow from the row of
y to the row of x when y is in the A fundamental support of x at Y.
Use the blocks above, or any grouping of rows admitting a topological
order for the arrows between groups.

Every block prefix is spanned by its own Y labels in A. Its X labels
are independent and equally numerous, hence span the same flat.
For a block first contract the previous prefix. Its X and Y are now
both bases on the block. Contracting the later X cannot change any
rank there, since these labels are independent over the whole block.
The same holds for the later Y. Consequently the local matroid
obtained by fixing all external labels according to X equals the
one obtained by fixing them according to Y. We inherit the P optimum
and induced X supports from the first description, the Q optimum
and induced Y supports from the second.

## Events on local orders

Fix any D ⊆ X and S ⊆ Y with no allowed pair between them. In each
block separately start in P order. Traverse its Q subsequence, promoting
Y to the front in a growing prefix. In each Y run promote its S members
first, then the rest. X winners can only disappear, since they only
gain predecessors. All disappear by the end. Each promotion displaces
at most one X because only the promoted label can newly win.

Make one event per run. Its demand is the number of D winners displaced
by the S part of the run. The sum of demands is at least |D|+|S|−n,
since only n−|S| other promotions are available. Thus a uniform upper
bound on the sum bounds the matching loss out of n by Hall's theorem.

For an event let V be the remaining Y of its block just **before**
the run, including the run, and let U be the X of that block occurring
after the first member of the run in Q. We can omit any x whose local
Y support misses V, as the already promoted Y span it. We can also
omit every x after the last run member in P, since such an x cannot
be displaced and is never an earlier P predecessor of one that can.
These sets can be chosen without knowing D or S.

Two events conflict if they are in the same block, or if some x in
one U has an A support member at Y in the other's V. Use **direct**
support, even if there are long directed paths.

## Price of an independent set of events

Take any conflict-free family. Reuse U,V for the respective unions.
Let K consist of any X labels whose Y supports in **both** A and B
miss V. The sum of the family's demands is at most

    4 (r_N(K ∪ U) − r_N(K)).                                  (1)

In particular any fractional cover of the events by such families
costs at most the sum of their weighted prices, by nonnegativity.
The parameters in (1) are independent of the Hall obstruction.

**One scan.** Contract W = Y outside V, discard X outside U, and
use P on what remains, promoting just the red-row members of S in
the tested runs to the front. Give each row an independent fair coin.
At the Y basis in A the restricted supports are induced, so there
are no exchanges across the participating blocks. This makes A a
direct sum there, each summand exactly the local block test with
the earlier Y contracted. The omitted earlier X are spanned locally.
Omitting a P suffix of X cannot affect any tested predecessor set.

For each x counted in the demand, its A bit is a win exactly when
its row is blue. To see this within the original local block, put
all X from earlier Q runs before the promoted prefix. This does not
change the span after the prefix since the earlier Y already span
those X. All cross-row X predecessors required by any promoted Y
are now present, as they precede it in Q. The rest respect P.
Zero crossing at X therefore evaluates x inside its row alone.
There its predecessors are those of the full promotion or the empty
promotion according to its coin.

In B the projected Y basis still has induced supports. Every
cross-column exchange respects P and remains nonimproving after
promotions. Thus x sees only its column. Changing its own row coin
cannot change its predecessors there. Indeed an affected y in its
cell is in S and comes before x in Q since x is after this local
Y run. It must already precede x in P by the choice of D,S.
So the B bit is independent of the coin that flips the A bit.
In expectation at least half the demand appears as disagreements.

**Rank accounting.** Insert K with W in both scans without changing
any later bit, since W spans K in both. Compare each scan to R.
All A and B winners survive there. The R rank increment from W ∪ K
to Y ∪ K ∪ U exceeds the A increment by at most

    r_R(Y ∪ K ∪ U) − r_R(Y ∪ K).

Indeed the A increment is |V|, and adding V to W ∪ K raises R rank
by at most |V|. The same holds for B. Thus the symmetric difference
is at most twice this rank price for every colouring. Comparing to
the expected lower bound proves (1).

## Paying for the tests

With a proper colouring of the block graph use one family for the
j-th local run in each block of a given colour. Each costs at most
4w. This gives the first bound.

For the second, mark the greedy basis of N in Q. Give each event
the interval from its first Y to its last retained X in Q, ignoring
events with empty U. For any family whose intervals lie in a window
I, let K contain all X strictly before I. Their supports at Y precede
them in Q in both matroids. Thus (1) costs at most four times the
number of marks in I, by the greedy rank increments of N.

Split at a median mark, colouring the events whose intervals contain
it. Recurse to either side on the remaining intervals. Unmarked
windows cost zero, testing singletons if necessary. With at most c
colours at every split, each level costs at most 4cw and there are
at most 1 + floor(log₂ w) levels for positive w. At w = 0 there
is no additional loss.

In the disjoint-pair case the [triangular structure](PAIR_BUDGET.md#a-triangular-structure-at-a)
gives singleton-pair blocks, and every off-diagonal A support goes
between disjoint intervals. Hence c = 1 suffices at every split.
More generally only simultaneous direct conflicts matter. For example
if the block graph is a path, even a long chain of dependencies costs
at most two colours globally. Such graphs occur already with binary
columns x₁ = y₁ and xᵢ = yᵢ + yᵢ₋₁, Q listing yᵢ,xᵢ in index order
and P listing all X first. At X the inverse has full triangular support,
yet each row is a pair and at Y only consecutive blocks interact.

## Verification and open step

[Lean](../../LinearMatroid/LocalBatches.lean) verifies stability of subset
ranks under the outside contractions given equality on the block,
and the simultaneous coin and local rank charge given the predictor
and scan hypotheses. The graph reductions, construction of those
predictors and covering argument are written proofs. Run
`python3 -B experiments/local_batches.py` for binary checks of local
displacements, joint predictions and rank bills using a maximum
Hall obstruction. A large strongly connected block can still contain
arbitrarily many mutually conflicting events. A general cheap cover
or a different way of combining such tests remains open.
