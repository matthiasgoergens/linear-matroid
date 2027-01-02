# A failed projection exposes a third contact

[Parallel blocks](PIVOT_BLOCKS.md) handle unbounded claw packings by charging each failed projection only for its own block.

The [paired witness screen](PIVOT_SCREEN.md) can discard a needed row
when a common row has a third cheaper changed neighbour. We can detect
this problem **during the screen**. One extra batch either certifies
every proposed discard or names a row and three such neighbours.
Keeping the three columns out of later pivots prevents repeated charges.

## Result

Minimise in a strict order. Fix a reference basis B and let G be the
unknown answer. In the fundamental graph put X = B−G and Y = G−B.
Assume only that the graph induced by X and Y has maximum degree two.
Other labels are called common.

A row claw consists of a common row and three distinct cheaper neighbours
in Y. A column claw is the reversed dual version, a common column and
three distinct dearer neighbours in X. Write h for the maximum number
of vertex-disjoint claws of either kind together in this **original**
graph. The two orientations have disjoint vertex sets.

**Theorem.** There is an exact algorithm using expected O((1+h)n)
weight comparisons on this input. It needs no bound on h, no identities
of changed labels and no promises on other weight orders. Charge for
choosing B separately. Verification and fallback preserve correctness
on all inputs. Interleave with the [earlier bound](CHANGED_PIVOTS.md)
to cap the factor on the degree-two promise by O(log₂(2 + log* n)).

For instance, removing one particular changed column may leave every
common row with at most two cheaper changed contacts. If the column
condition already holds, this gives h ≤ 1, even when every common row
violates the old bound. More generally a set of t labels meeting all
claws gives h ≤ t. Conversely a maximal packing supplies a cover of
size at most 4h. Neither object is needed by the algorithm.

For a concrete family take the binary path in [certified pivots](CHANGED_PIVOTS.md#why-a-constant-number-of-rounds-is-too-much-to-expect)
with k ≥ 3 columns. Add a common unit row for every pair of columns
other than the first, putting ones in that pair and in the first
column. Set the extra rows after the columns and before the path rows.
The columns and extra rows form the optimum by independence projected
onto the path rows. Every extra row has three cheaper changed contacts,
and the graph of pairs is complete, yet h = 1.

## Lifting the screen on any matroid

Here is the local lemma, independent of degree assumptions. Work at
a current basis with outsider set O. Suppose C ⊆ O consists of known
winners. Let W be rows, each with exactly two cheaper neighbours in C.
These two neighbours are its key.

In the dual, maximise on C ∪ W after contracting O−C. Write A for its
optimum basis. This costs expected O(|C|+|W|) comparisons by the
[two-forest screen](PIVOT_SCREEN.md#the-projection-lemma) since each
witness has just two cheaper contacts in C. The full dual has basis

    D = A ∪ (O−C).

Indeed O is a basis and C spans the projected problem. For every
w ∈ W−A find the cheapest element of its fundamental circuit at D
in the full dual. All queries together cost expected linear comparisons
by [shared extrema](../../THEORY.md#verification-and-sampling).
A returned element wins in the primal by the cocircuit rule.

* A return of w certifies it as common.
* Otherwise the return is a column y in O−C. Every circuit member
  in A is dearer than w by projected optimality, since exchanging
  it for w would remain feasible after contraction. Thus y is
  cheaper than every witness in the circuit.
* Some witness a in that circuit touches y in the current fundamental
  graph. Otherwise O−y spans every other circuit member in the dual
  and consequently y itself, impossible. The algorithm can find a
  by unweighted tests.

We have learned a third cheaper winning column for a, distinct from
both members of its key. Under the degree-two promise a must be common.
Without that promise the three contacts and the primal winners are
still certified. The same lifting argument works for any key size
given a solution of the projected problem.

In the [previous counterexample](PIVOT_SCREEN.md#why-a-third-cheaper-contact-matters)
the projected answer keeps a over x. The full dual circuit is
{x,a,y3}. Its minimum exposes y3 at a and prevents the false discard.

## The two copies and the frozen columns

Run the two orientations of [the screen](PIVOT_SCREEN.md#two-copies-keep-the-right-price-inequalities).
Each copy maintains its own frozen set F of certified changed columns,
initially empty. Share every common retirement between the copies.
Changed pivots remain local. A round is planned in both copies before
committing pivots. The following instructions use the local orientation.

1. Compute the ordinary row minima and column maxima. Plan the distinct
   row-minimum pivots from rows returned as maxima, one per distinct
   target. Write p₀ for their number and q = |F|. If p₀ ≤ 2q, finish
   in this copy by the small case below. Otherwise omit all pivots
   targeting F.
2. Pair rows with the same non-self nomination, leaving at most one
   unmatched per group. Use the [pair questions](PIVOT_ENDPOINTS.md#one-extra-batch-per-round).
   Each success settles a common row. Each failure gives a distinct
   witness with two certified cheaper changed columns. Include F and
   all winning columns from the ordinary and pair questions in C.
   For each witness use a shared minimum on its other neighbours in C
   to detect a third cheaper contact. Retire every such witness as
   common. The remaining keys are exact in C.
3. For keys meeting F group witnesses by equal key and take disjoint
   triples, leaving at most two per key. Settle one row per triple
   by the [hyperplane question](PIVOT_TRIPLES.md#from-one-failed-pair-to-one-witness).
   Leave the other members and leftovers for future rounds.
4. Apply the lifted screen to the witnesses whose keys avoid F.
   If all discards are certified, retire those rows. If a third
   contact is exposed, **abort the round before pivoting**. Add
   that key and the new column to F in this copy, retire its centre
   a as common in both copies and restart. Discard the other plans.
   The three newly frozen columns are distinct and avoid F because
   y lies outside C.
5. On joint success retire the certified common labels including
   self-nominating rows, then take the planned unfrozen pivots.
   As before these work in increasing target order for the proof,
   without sorting. Omitting any subset does not affect legality.
   Common retirements simply induce subgraphs.

If instructions conflict, abort the speculative algorithm. Always
verify the lifted proposal in the original matroid and fall back to
the general solver on failure. This also covers inputs off promise.

## A failed round consumes an original claw

The changing graph matters. A triple found late need not have been
present at the same labels in the original graph.

In the analysis give every original changed column a single current
destination, initially itself. A pivot of row x and column y redirects
all origins at y to the unique other current changed neighbour of x
if present, or to nowhere. Other destinations are unchanged. The
degree bound persists by the [pivot fill rule](CHANGED_PIVOTS.md#why-the-degree-two-bound-survives).

Every current cheaper changed contact v of a surviving common row a
is the destination of an original cheaper changed contact of a.
Indeed an old contact keeps its origin. A new one can only replace
the pivot column y via x. The minimum property gives y cheaper than v,
so y was a cheaper contact too. Its origin transfers to v. This
proves the invariant regardless of cancellations.

When a claw is found, choose one such original contact for each of its
three leaves. They are distinct since the destination map is a function.
From then on those destinations are frozen, so the same origins cannot
witness any future fresh leaves. The centre is retired immediately.
Apply the same argument in the other orientation. Thus there are at
most h failed rounds in total and at all times q ≤ 3h in either copy.

## Comparison bill

Write k for the remaining changes on either shore of one copy. As in
the previous screen, k ≤ 4p₀. Thus the small case has k ≤ 8q. Finish
with ordinary [certified batches](CHANGED_PIVOTS.md), dropping the
freeze restriction. At least one change per shore goes each round,
so this costs expected O((1+q)n) comparisons including the final test.
In a successful ordinary round at least p₀−q ≥ k/8 pivots remain.

For a live common rows, p pairs and s unpaired non-self nominations,
2p+s ≤ a+k and s ≤ k. Of the f failed pairs, let u witnesses be
retired for a third contact or sent to the lifted screen. The other
witnesses comprise t triples and l leftovers. Thus

    f ≤ p,     f = u+3t+l,     l ≤ 2qk.

There are at most qk keys meeting F. The lifted screen keeps at most
k witnesses since its rank is |C|. Counting distinct retirements gives

    a' ≤ 2p+s − (p−f) − t − u + k,
    6a' ≤ 5a + 12k + 4qk,      8k' ≤ 7k.

Use Q = 3h throughout the analysis, so the potential never increases
when a column is frozen. The inequalities give

    a+k + 6a' + (104+32Q)k' ≤ 6a + (104+32Q)k.

Summed over both copies, the two a terms count every live common label
once. The two k terms account for the changed labels up to a constant.
Every successful round costs expected linear comparisons at the current
size. Failed rounds only decrease the potential and cost expected O(n)
each, at most h times. This proves the bound.

## Checks and remaining issue

[PivotClaws.lean](../../LinearMatroid/PivotClaws.lean) proves the
support implication from ranks, the price test, persistence and
freshness of frozen origins, and the cost inequalities. The circuit
interpretation, packing induction and full algorithm are written proofs.
[Binary checks](../../experiments/pivot_claws.py) exercise the previously
failing pairing and both orientations, checking the traced origins and
the size bounds against greedy. They use sorting for the inner solve.

The cost still depends on disjoint failures. A useful next target is
to process many failed circuits together without revisiting their
unrelated rows, or to show that many disjoint claws provide another
way to certify a linear fraction of labels.
