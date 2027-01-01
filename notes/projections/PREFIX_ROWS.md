# Two copies and the circuits of an unknown order

[Nomination tails](NOMINATION_TAIL.md) skip long collision paths by dropping representatives and charge the remaining rank to fractional group overlap.

[One short explanation](SHORT_RELEASE.md) gives a recursive sufficient condition using minimum instead of maximum prices on a hidden projection.

[Combining pair projections](RELEASE_FOLD.md) makes the two-thirds
step repeatable. Each surviving winner needs at most a third as
many released rows at hidden prefix width two. One projection
can still realise the whole pair union at width three, and can
fail at four even on two binary bases.

[Small row releases](RELEASE_WITNESS.md) certify two thirds of
the winners in one expected linear batch at hidden prefix width
two. An adaptive sampling inequality controls the release sizes
for arbitrary matroids.

[Parallel classes](PARALLEL_TREE.md) give a graphic model for every
interleaving when the incoming rows have only singleton and pair
circuits after each prefix of the old basis.

[One defect charge per round](ROUND_DEFECT.md) allows hidden
exceptional rows reused across arbitrarily many explanations.

Minimise with a fixed strict tie break. Choose a basis B of M and,
independently, a basis D of the reversed dual. They need not be
complements. No information about the greedy order is required.

**Theorem.** There is an always correct algorithm using expected

    O( ∑_{x wins} c_B(x) + ∑_{x loses} c_D(x) )

weight comparisons, plus the cost of choosing the bases. The prices
below are defined on the **original** instances. They are never
queried. In particular a bounded average price gives linear comparisons.
All structural work is free.

For a prefix P of the true order look at the matroid on the original
rows B with rank function

    N_P(X) = r(P ∪ X) − r(P).

Keep contracted rows as loops. At the arrival of x, with P the
strictly earlier labels, let c_B(x) be the largest size of a circuit
of N_{P+x} that was independent in N_P, or zero if none. In the dual
use D and the reversed order throughout.

Equivalently, for a winner x take the **largest inclusion-minimal**
set T of rows with x in cl(P ∪ T). Indeed T must be independent
over P or one could drop a redundant row. Contracting x then makes
T dependent and leaves every proper subset independent. Conversely
such a new circuit spans x over P and no proper subset does. Every
winner has a witness since B spans. A loser leaves all ranks unchanged.

For price at most two this has a simple interpretation. At every cut
the rows still standing consist of independent parallel classes and
loops. A winner grounds a class or joins two classes. To see this,
each circuit first appears as a new circuit, and a loop or parallel
pair stays dependent. Conversely if every winner has **some**
explanation of size at most two, induction gives the same description.
In a partition into independent classes choose one representative
of each, including the endpoints of a minimal explanation. On that
basis the new element has just those endpoints as fundamental
support. After contraction delete one endpoint from this basis.
The missing endpoint is now a loop or parallel to the other one.
Old parallelisms persist. This argument for passing from some
explanation to all explanations is specific to two.

Thus both sides can use the full hidden cheaper prefix, whereas
[predecessor forests](../graphic/PREDECESSOR_FOREST.md) need identified
predecessors and work with a promise on just one side.

## Algorithm

Maintain one common set U of undecided labels and **two separate
contraction histories**. Initially U is the ground set. In each copy
keep a basis R of its current contraction, initially B or D.

1. For every row b of R ask for the cheapest label of U outside
   the flat spanned by R − b in this contraction. Batch the queries
   by [set minima](../../THEORY.md#verification-and-sampling).
2. In this copy contract the distinct nominees W. For each w in W
   drop one arbitrary row nominating it from R. Keep all other rows.
3. After both copies finish the round on the same U, mark primal
   nominees in and dual nominees out. Remove both sets from U.
   Stop when U is empty.

A label settled by the other copy can remain a row. It is available
for rank queries but never again for weight comparisons. In particular
one must **not** delete that label from the underlying matroid.

### Why it works

In either copy let K be its past contractions. Inductively they
are original winners in that polarity. The optimum after contracting
them consists of the other original winners, since the original optimum
is feasible with these labels forced. All those winners are in U.

The first label outside any proper flat wins, since all earlier labels
are in that flat. Thus restricting the queries to U changes **none**
of the minima, even if the omitted labels include the row b itself.
The two sets of answers are disjoint by basis duality.

Write R' for the retained rows. For each nominee w the hyperplane of
its dropped representative contains R' and every cheaper uncontracted
label, and excludes w. Adding W to R' in increasing order therefore
raises rank every time. The resulting set has full basis size. This
also proves that R' is a basis after the contraction. The algorithm
never needs to order W.

### Why old prices still apply

Fix any original price cut P. After any number of rounds and for
every subset X of the remaining rows,

    r(P ∪ K ∪ X) − r(P ∪ K) = r(P ∪ X) − r(P).              (1)

Initially this is immediate. For one round start in the contraction
by the old K. The nominees in P are already present. Add the other
nominees in increasing order. Each raises rank by one both with and
without X, by the representative hyperplane just used. Thus the
difference is unchanged. Restricting to retained rows completes the
induction. This works at **all cuts simultaneously**.

Consider a group nominating x and take the cut P immediately before
x. In the current contraction choose an inclusion-minimal explanation
T of x over P using current rows. Every nominating row belongs to T,
since otherwise its hyperplane would contain x. Hence T is nonempty
and becomes a circuit just at x. By (1) before and after x it was
independent and becomes a circuit on precisely those same rows in
the original instance. Additional original rows cannot invalidate
a circuit on T. The group has size at most c_B(x), or c_D(x) in
the other copy.

### Paying once

At the start of a round the two ranks sum to |U|. They count exactly
the unsettled winners and losers. So the two batches of set minima
cost expected O(|U|) conditionally on the history. The nomination
groups partition the rows, so |U| is at most the sum of prices of
labels settled **in this round**. Each label pays once. This proves
the theorem. In fact the exact structural scan count is the sum of
the actual group sizes. The maximum over explanations is just an
upper bound independent of all pivot choices.

If the maximum price is d, each copy halves its rank in at most d
rounds. At width two with exceptions, writing e_i for the sum of
positive excesses above two of group sizes in one copy in round i,

    2^k r_k ≤ r_0 + ∑_{i<k} 2^i e_i.

The total-price argument needs no halving schedule.

## Examples and limits

* In a matrix [I | A] with A invertible upper triangular, put the
  outside columns first in increasing index, then the identity
  columns in increasing index. Use complementary rows in the dual.
  The first j outside columns span the first j coordinates. The
  dual matrix is −Aᵀ with reversed scan, so both prices are one
  on winners, even if every triangular entry is nonzero. All
  identity labels can be wrong in the primal reference.
* A long circuit can make the price bound pessimistic. In a
  rank-r circuit on r+1 labels choose r rows and put the outsider
  first. Its explanation needs every row. As the rows arrive the
  circuit shortens by one each time, giving quadratic total price.
  Each winning row itself has a singleton explanation, alongside
  the explanation using all other still uncontracted rows. The first primal
  group contains all rows and the dual settles the last label.
  If we always drop the earliest remaining row, the dropped
  row becomes the next common nominee. Dropping the latest row
  instead leaves only self-nominations in the next round.
* On a uniform matroid of rank r on 2r labels, with all outsiders
  first and complementary reference rows, each side nominates a
  single label per round. The scan sum is quadratic. Ordinary
  selection solves this order and every other in linear comparisons.
  This is a limitation of the accounting and nomination strategy.

## Only one side available

If just the primal prices are bounded by d, run d rounds per halving
using at most n candidates each time. Put H = 1 + log* n and
L = H log₂²(2H). After O(d log(2H)) rounds the rank is at most
n / (L (1 + log₂ L)). Predict the empty set in the residual and
apply [repair](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
with the [general bound](../general/FLOOD.md). This costs expected O(n) more,
for O(n d log(2H)) overall. A sampled restriction can drop earlier
winners and destroy the prefix promise. Applying the promise
recursively to such samples would need a separate proof.

## Formal scope

[PrefixRows.lean](../../LinearMatroid/PrefixRows.lean) checks the rank
invariance for successive future additions, inheritance under
restriction, the minimal-explanation circuit and collision bounds,
the omitted-label flat lemma, halving, discounted exceptions and
summation given a permutation of settlements. The algorithmic
invariants linking those lemmas, duality, set minima and the
comparison bound as a whole are written arguments.
