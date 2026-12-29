# A failed projection and a way to peel layers

[Disjoint frontier maxima](SHORE_MAXIMA.md) improve the product
below to O(m (L(m) + h)) with the same middle term.

Let W be an m-label vertex cover of the [possible-exchange graph](SWAP_COMPONENTS.md)
under a strict comparison order P. Put C = E−W. Here m ≥ 1 and
L(m) = (1+log* m) log₂(2+2 log* m). Only comparisons are charged.

The [projected solve](PROJECTED_SHORE.md) uses O(m L(m)) expected
comparisons when W also meets every Hasse edge. Dropping that
hypothesis can break its key counting lemma even at height two on C.

**Layer theorem (written proof).** If no C label lies strictly between
two W labels in P, and the longest chain in C has h labels, the
whole minimum basis can be found in expected O((1+h)m L(m))
comparisons on each input. In particular **bounded height suffices**
in this case, irrespective of the number of labels or the number
of edges between them. With b labels of C between W labels add

    O(m log₂(2+b/m))

comparisons. This term can be omitted if all comparable pairs among
those b labels have a W label between them. Take the minimum with
[the unsorted bound](FREE_SHORE.md) for long chains.

## What fails with a single projection

Take the uniform rank-m matroid, m ≥ 6, with m core labels W, one
gate z, and a label c_S for each (m−2)-subset S of W. Require z
and every member of S to precede c_S. No other relations are needed.

* No two C labels can exchange. The gate and every extra are ordered.
  The prerequisites of two distinct extras together already have
  rank m. Thus W is an exchange cover.
* Take the legal reference basis W, obtained by putting it first.
  The projected minimum slack h(I) is identically zero: I itself
  lifts each core subset I with zero slack. The projected vector
  cannot distinguish any two core orders.
* Every extra can win on the prefix S,z,c_S and can lose when W
  comes first. Thus the family left by the projected vector has at
  least m(m−1)/2 undecided extras. Even a solver given the entire
  public table of h has no reason to compare core labels to find
  that vector.

This refutes the 2m bound for an arbitrary reference in the proof
without its Hasse assumption. The layer algorithm deals with z first.
A different single reference could also help. There is no comparison
lower bound here. Replacing z by a chain of k gates and taking
|S| = m−k−1 gives the same obstruction with binomially many extras.

## One operation

Partition the current labels as A, W ∪ X, B in that order, with
the part index nondecreasing along the current comparisons. Here
X ⊆ C is the layer we want. Pretend that A goes first and B last,
leaving the **actual** relative order inside the middle part. This
is a legal extension after choosing any legal order within each
exterior part. All comparisons of X to W are preserved, hence all
decisions on X are correct by the [fixed-round criterion](SWAP_COMPONENTS.md#exact-final-round).
In particular, **do not commit any decisions on W** from this solve.

The middle problem is an ordinary minor: contract A and delete B.
It has no internal possible exchanges on X. Any legal square in
the middle lifts by adjoining A. Use the projection theorem if X
is an antichain or if every comparison within X factors through W.
Otherwise use the two extreme orders. These cost O(m L(m)) and
O(m L(m) + m log₂(2+|X|/m)) respectively. All comparisons made
are on actual middle keys. Retain the transcript. The computed
decisions on X hold on every extension of it by replay.

Return to the original current problem, contract the winners of X,
delete its losers and remove X from the comparison order **after**
transitive closure. W is still a cover. Indeed every remaining
extension lifts to an extension before removing X, and greedy
restricted to the survivors is greedy in the fixed minor. This
follows also from optimality among bases having those fixed bits.
For an available pair in the remaining order, lift its preceding
ideal by including all predecessors of the ideal and of both keys.
This includes no new remaining label and neither key. The two
orders swapping the adjacent keys can therefore be lifted with
identical exterior placements. A changed decision in the minor
witnesses the same possible exchange before removal. Extra
comparisons can only remove possible exchanges.

## Scheduling the layers

Let A consist of C labels with no W predecessor, B of those with
a W predecessor but no W successor, and X of the remaining b labels.
A is an ideal and B an upper set. Process X first if nonempty.
A and B stay an ideal and an upper set after removal because the
new comparisons are confined to the middle. This pays the possible
extra term just once.

While A is nonempty take its maximal labels as the next X, keeping
the rest of A first and B last. While B is nonempty take its minimal
labels as X, keeping the rest last. These are antichains. No new
comparison can create a path into the remaining initial ideal or
out of the remaining upper set. In particular the induced order
within each untouched side does not change. This takes at most
2h antichain steps. Finally solve the remaining W minor once. With
only one side present, as in the gate family, h steps suffice.

The proof applies more generally to any such schedule of middle
parts. The use of extrema depends only on the layers where the
Hasse test fails. Finding schedules and computing closures are
unweighted operations.

## Checks

[ShoreLayers.lean](../../LinearMatroid/ShoreLayers.lean) verifies
legality of the simulated priority order, preservation of the
target membership using the possible-exchange theorem, and the
prefix lift for two available labels. The minor and complexity
arguments are written proofs. The [finite check](../../scripts/check_shore_layers.py)
compares layered decisions against full greedy on 11,257 orders
over seeded six-label uniform and binary examples, including 6,760
multi-layer runs. It uses the full middle order in place of a
comparison solver and checks the reduced ideal tables and cover
at every step. It also checks the gate counts for m from 6 to 16.
