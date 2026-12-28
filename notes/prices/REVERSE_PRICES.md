# When exchange prices run backwards

**Update.** [Two choices per round](../certificates/SECOND_CHOICE.md) allow the
factor 36^d below to be replaced by 2 · 71^⌊d/2⌋, adjusting the
absolute constant K. Take the smaller of the two factors.

A staircase can have many exchanges in disjoint weight ranges. A
collection of independent pairs can have a large induced matching.
For the following price search to be expensive, the **same** rows
must exhibit both phenomena, in the **reverse** of a reproducible
order. On a hypothetical hard prior this must happen repeatedly
even if we remove the labels of each obstruction as we find it.

## The order and the intervals

Work at the true minimum basis G, using strict ranks r from 1 to n.
An outsider y has as neighbours the winners x with G−x+y a basis.
We can use either the full graph or just the edges still uncertified
by a preliminary comparison transcript P. We may remove an arbitrary
set S of labels first. Write N(y) for the remaining neighbourhood.
We can also work in the dual with priorities reversed.

Fix k ≥ 1. Ignore rows with fewer than k neighbours. In every other
row mark the k most expensive neighbours T(y). Impose on the winners
the precedence constraints

    N(y) outside T(y)  before  every member of T(y).

Take a reproducible linear extension π, e.g. break ties in topological
sorting by label. We can add known comparisons among winners. The
true order is a witness to feasibility. Sort rows by increasing
**first position** of T(y) in π, breaking ties by label. Give y the
closed interval of integer gaps

    [l(y), u(y)] = [min r(T(y)), r(y) − 1].

A reverse run is a subsequence of this row order with each interval
strictly to the left of the preceding one. Its length is measured in
rows. The decoder will know the row order without knowing the ranks.

**Separation.** In a run, each row and its k marked neighbours form
a star. These stars occupy disjoint rank ranges and there are no
cross-edges between them in the chosen graph.

Indeed for earlier i and later j in the run, r(j) ≤ l(i), strictly
since j is an outsider. Thus T(i) misses N(j). If x in T(j) touched
i it would be unmarked there, so π would place it before the first
mark of i. That contradicts the row order.

With the full graph these stars give a minor equal to a direct sum
of copies of U(k,k+1). Contract all winners outside their marked
sets and keep just the stars. Each remaining fundamental circuit is
exactly its star, and the independent retained winners give equality
in the sum of ranks. See [the rank argument](CIRCUIT_PRICES.md#2-a-short-price-menu-with-exceptions).
With certified edges suppressed we make **no** such minor inference.

**An antichain even with extra information.** Choose π on all
labels, extending P, all exchanges directed from G to its complement
(including edges omitted from the working graph), and the marking
constraints. Also put the cheapest mark before the other marks of
its row. Its identity is already paid for in the code below. Hence
the first mark b(i) is now the true cheapest mark.

For any preceding i and later j in a run, and **every** label x in
the star of j, we have

    π(b(i)) < π(b(j)) ≤ π(x),       r(x) ≤ r(j) < r(b(i)).

So even given G, the marks and their minima, the transcript cannot
determine the relative order of b(i) and x. The two displayed orders
witness both possibilities simultaneously for all these pairs.
Both give G by the exchange criterion and preserve the marks by the
precedence constraints. Here the information revealed excludes the
price histogram and colours. This is about compatible inputs, with
no claim that both orders have positive prior mass.

In particular the first marks form an antichain. **Every permutation**
of those marks extends to a compatible input. Add the desired order
on the antichain before topological sorting. A cycle would require
a nonempty path in the old constraints between distinct antichain
members, or a cycle in the added total order. Different runs can
have dependencies, so this gives no factorial product across runs.

For an example take m successive groups of m pairs. Within each
group put all winners before all outsiders. Each outsider touches
its own winner and every winner in strictly earlier groups. This is
a binary example, using identity columns for winners and incidence
columns for outsiders. At k = 1 a single group gives an induced
matching of size m, and one pair per group gives m disjoint weight
ranges. Yet the constraints force the groups into chronological
order and within each group the intervals overlap. The longest
reverse run has length one, for every extension.

## A comparison theorem for any chosen rows

For a set A of rows, suppose its longest reverse run has length at
most t, with t ≥ 1. Keep the original row order when restricting to
A. For 0 < η < 1 we can spend

    O(n log₂(2kt) / η)

comparisons after P so that, outside an additional set Z of at most
ηn labels, every surviving row of A has at most k−1 uncertified
neighbours outside S ∪ Z. **No advice is supplied.** The algorithm
knows k, t and η. The guarantee holds simultaneously for all such
choices of G on compatible inputs, S, A and polarity, with Z allowed
to depend on the choice. Run the search separately in both polarities.
As usual, search over unweighted objects can be exponential.

**Interval lemma.** A list of nonempty intervals admits a choice of
one point per interval partitioned into t nondecreasing subsequences
exactly when every reverse run has length at most t. Necessity follows
because every choice decreases strictly on a reverse run. For
sufficiency colour each row by the longest reverse run ending there.
For same-colour rows i before j, l(i) ≤ u(j), or the run at i could
be extended. Therefore the running maximum of lower endpoints in
each colour works.

**Code.** Send masks for G, S and A, plus the graph convention.
Send the multiplicities of winners in the marked sets of **all**
eligible rows. The sum is at most kn, giving at most
binom((k+1)n,n) possibilities. The true assignment uniquely maximises
the sum of marked ranks row by row. Another assignment with the
same multiplicities would tie, so the decoder can reconstruct the
sets by enumeration. This fixes π. Send the identity of the cheapest
mark in each eligible row by index in its label-sorted set.

For the m eligible rows of A send their colours, the histogram of
the chosen points, and the sequence of colours when all points are
merged in increasing order. Read each point into the next row of
its colour. Ties do no harm. This takes at most

    2m ⌈log₂ t⌉ + n + m + 1 bits

by stars and bars. A separate full histogram per colour would spoil
the estimate. The whole code takes O(n log₂(2kt)) bits. We may also
choose π from an explicitly indexed family of exp(O(n)) extensions.

**Search.** Give each coded row its chosen point as price. Cover
every incident edge except those to the k−1 marks other than the
cheapest. Give a winner the minimum price of a row covering its edge,
using arbitrary defaults for unused labels. Every covered edge obeys

    r(x) ≤ p(x) ≤ p(y) < r(y).

Enumerate the price menu from all codes. The [two comparison
passes](PRICE_CHAIN.md#1-insert-only-at-forecast-slots) certify the
direction of all such edges except those touching Z. In particular
the chain probes actually imply the comparison in the transitive
closure, which is stronger than agreement with one guessed basis.
Rows of degree below k already meet the target.

Thus it suffices on every recursive input to get a constant fraction
of rows with bounded reverse runs for fixed k, after linear preparation
and with S empty. This follows by the [partial-row nomination
argument](CIRCUIT_PRICES.md#how-little-of-the-structure-is-needed)
with k−1 exceptions per row. It yields expected linear comparisons.
At k = 1 with all rows and S empty the inversion matching immediately
bounds the basis error by ηn.

## What a hard prior would have to contain

Use the [record prior, rate R and absolute constant K](../entropy/DECISION_PRICE.md).
After an experiment of expected cost C, let M(S) be the largest
number of rows outside S with no reverse run longer than t, including
all low-degree rows. Maximise also over the two polarities and both
graph conventions. Put d = k−1, a = 35 · 36^d. Then

    E max_S (M(S) − a |S|)₊
      ≤ (1+a)ηn + 2 · 36^d (C + O(n log₂(2kt)/η) + Kkn)/R.    (*)

**Proof.** After the price searches choose publicly a basis, polarity
and removed set D maximising

    number of basis rows outside D with retained degree ≤ d
      in the graph outside D, minus a |D|.

Retain every exchange unless certified in the correct direction for
that candidate, including known improving exchanges. The maximum is
nonnegative by D empty. Suspend the outsiders in D. Each counted
row has at most d cheaper unsuspended partners. Hence (2) of
[Decision price](../entropy/DECISION_PRICE.md#cheap-rows-at-any-chosen-basis)
bounds the expected maximum by the second term of (*), since the
number suspended is at most |D|.

For comparison with this public maximum, take the true basis in
the polarity making the coded outsiders basis rows (dualise and
reverse priorities), and D = S ∪ Z. The score is at least
M(S) − ηn − a(|S|+ηn). This works for the hindsight maximiser S
on each input. No sum over possible removed sets is needed.

**Packing.** If R diverges, take C = O(n), fixed k, t growing as
⌊2^(√R)⌋ and η = R^(−1/4) for R > 1. The right side is o(n).
With probability tending to one the maximum in (*) is o(n) by
Markov's inequality. Two consequences hold simultaneously.

* With S empty and a fixed extension, any maximal family of
  row-disjoint runs of length t+1 covers all but o(n) rows. Different
  runs here may reuse winners.
* Start on the side with at least n/2 outsiders. Repeatedly take
  **any** run of length t+1, remove all its stars and recompute marks
  and the extension on the remaining graph. At termination all
  remaining rows qualify for M(S), so n/2 − |S| ≤ a|S| + o(n).
  At least n/(3(1+a)) labels have been packed for sufficiently large
  n. These runs are vertex-disjoint. Separation applies inside each
  run. Cross-edges between different runs are allowed.

This is a necessary condition, not a contradiction. Finding the
stars from the comparison transcript alone is still open.

## Checks

[Lean](../../LinearMatroid/ReversePrices.lean) proves the interval
construction, strict decrease along runs, pairwise separation,
the two-order incomparability implication and the terminal packing inequality. The code length,
search reduction and hard-prior argument above are written proofs.
[The checker](../../scripts/check_reverse_prices.py) tests 150,660 combinations
of strict orders, forward bipartite graphs on 3+3 labels and k from
1 to 3, plus a three-star reverse run at k = 2. It decodes the
multiplicities and merged prices, checks separation, exhausts
smaller colourings and verifies the edge exceptions.
