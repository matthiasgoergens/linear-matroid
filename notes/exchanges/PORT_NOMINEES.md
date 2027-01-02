# One deletion bounds all false nominations

[Third-neighbour deadlines](THIRD_DEADLINE.md) use the same short lists to certify winners on arbitrary matroids without a popularity promise.

In the [balanced path algorithm](PROJECTION_PORTS.md#result) we see
a set of rows with two known cheaper winning neighbours each. We
want to know whether there is a third. Ask all rows for their cheapest
remaining improving neighbour. This is risky because that neighbour
might lose. But **the number of distinct wrong answers is at most
the number of exposed ports**. The proof takes one restriction of
the original matroid and does not require the degree promise.

## A simultaneous bound for any matroid

Minimise in strict price order. Take a reference basis B, optimum G,
outsiders O, winning outsiders Y = G−B and certified C ⊆ Y. Call an
exchange at B active when its column is cheaper than its row.

Let W be any rows, and let Q ⊆ C contain all their active contacts
in C. Each w in W nominates the cheapest active neighbour in O−C,
if any. Thus a nomination is a minimum on the fundamental cocircuit
after removing Q. Every nominee wins in the restriction deleting Q.
All of G−Q also win there by greedy monotonicity. Consequently

    distinct losing nominees ≤ |Q|,
    distinct nominees ≤ |Q| + |Y−C|.

The restriction is never solved. Each row could even use a different
deleted subset of Q provided the nominee is outside Q and wins after
that deletion. Further deletion preserves all such winners.

## A comparison algorithm

Assume as before that the active graph between B−G and Y has maximum
degree two. In each orientation, count for each **losing** outsider
how many rows have it among their first three active neighbours
(cheapest first). Let D be the largest count, zero for empty lists.
We may count only rows with at least two active contacts in Y.
The reverse orientation takes the dual and reverses prices.

**Theorem.** Given B, expected O(n log₂(2+D)) comparisons suffice,
without knowing D. For a supplied upper bound d ≥ D the cost is
O(n + n log₂(1+kd/n)), where k = |Y| and n > 0. There is no cap
on the popularity of winning outsiders.

Follow [the port tests](PROJECTION_PORTS.md#from-visits-to-distinct-pairs)
through the choice of representatives. For now use a valid guess d.
Let W be the representatives, g their number, Q their key endpoints,
v the number of exposed ports and m the current deficit |Y−C|.
Then |Q| ≤ v ≤ 2m. Apply the nomination rule above. Precompute
the first three active neighbours per row in the original matroid
by three batches of [shared extrema](../../THEORY.md#verification-and-sampling)
and comparisons with the rows. Each representative has exactly two
active contacts in C. Its first active neighbour outside C, if any,
is therefore on the stored list. **Keep even settled common outsiders
on these lists.** Skipping them could invalidate the popularity bound.

* A nominee with more than d votes wins by the promise. Certify
  it and retire every voting row as common since it has three
  active winning contacts.
* At most d(v+m) rows vote in smaller groups. Leave these alone.
* Rows without a nominee have no other active contacts. Apply the
  [two-contact projection](PIVOT_SCREEN.md#the-projection-lemma)
  on their key endpoints. Every changed row among them survives,
  and at most v rows survive in all. Retire the rest as common.

Refresh certificates at the end of the pass. The projection costs
expected O(g+v) comparisons, and there are no lifted tests. With p
retirements in these steps we have

    g ≤ p + v + d(v+m) ≤ p + (3d+2)m.

Insert this into the [visit inequalities](PROJECTION_PORTS.md#total-cost).
With a single-row payments, b direct pair payments and h triple
payments, the number w of rows tested satisfies

    w ≤ 6(a+b+h+p) + (18d+14)m.

The payments sum to O(n). Cap the remaining term at n and use
m ≤ k/2^i in pass i. The initial passes with (18d+14)k/2^i ≥ n
cost O(n(1+log₂(1+kd/n))) altogether, and the tail sums to O(n).
All other cache charges are as in the port algorithm.

For unknown D try d = 2^(2^j) for j = 0,1,... up to the first
guess covering n. Restart from B and verify each proposal on the
original matroid. Abort inconsistent runs. To bound even invalid
runs, allot K n 2^j comparisons including verification, with K
large enough that a valid run times out with probability at most
1/4 by Markov's inequality. Use fresh randomness. After the first
valid guess the expected remaining cost is a geometric sum with
ratio at most 1/2, repeating the last budget as necessary. Interleave
a general solver to guarantee correctness and termination off the
degree promise. The extra verification is essential since a wrong
guess can retire a changed row.

## Example with many misses and dense common contacts

Use the [extended binary clique](SCREEN_DEFECT.md#quadratic-rank-loss-zero-misses)
with s ≥ 6, but put **all** path columns Y, including the private
ones, before every row. Add one parallel copy of each Y column,
then arbitrarily many copies of the sum of the private columns
and the first and third path columns. Order the blocks as follows.

    Y, parallel copies, copies of the sum, extra rows, original rows.

The sum has at least three original entries by path spacing. Each
extra row meets either one or three of its summands, so the sum
touches every extra row. Triangularity still gives the optimum Y
and the extra rows. All added columns lose. The common rows and
common columns can therefore have quadratically many active edges.

Forward, an extra row sees five members of Y first. An original
row sees its one or two path columns and their copies before any
sum. Only the first path row can need a sum to fill its list.
Each losing column thus has at most two votes. In reverse, the
losing outsiders are the extra rows. No sum lists one among its
three dearest rows. Each extra row touches just five path columns
and their five parallel copies apart from the sums. Thus D ≤ 10.

For P consisting of the p_i and W all extra rows, every row
precedes every coordinate in the maximising scan of the dual
after contracting common columns. All P are delayed past the scan.
Thus the [filtered miss count](SCREEN_DEFECT.md#delaying-coordinates-gives-a-sharper-bound)
equals the full rank loss binom(s,2) − s + 1. The clique still
admits linearly many disjoint triples. This separates the sufficient
conditions even on dense common contacts.

[Lean](../../LinearMatroid/PortNominees.lean) checks the cocircuit
test from hyperplane rank, the simultaneous false count from greedy
rank and the representative bill. The use of the cache, the example
and the expected comparison analysis are written proofs.

The unresolved case is a popular **losing** nominee. All its votes
can be explained by one deleted port. The simultaneous bound limits
how many such labels need resolving but does not identify them.
