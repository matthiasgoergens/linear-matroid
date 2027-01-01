# Exact worst-case error of the fundamental matching prediction

[Row maxima](ROW_CONTRACTION.md) can reduce this worst price from m to one with a single batch of set extrema. They give a contraction certificate for arbitrary equal-rank relaxations.

Fix **any** basis B in any matroid M, rank q. Join each row i of B
to labels x with B−i+x a basis, including i itself. A column of
this graph is the fundamental support of x. The auxiliary transversal
matroid N declares a label set independent if it can be matched into
the rows. Let Y and G be the greedy bases of N and M on the same
strict order. The identity matching shows that N has rank q.

**Theorem.** Fix any basis Y of N, with any perfect matching i ↦ yᵢ.
Draw i → j for distinct i,j when i supports yⱼ. For each strongly
connected component D put

    Y_D = {yᵢ : i ∈ D},
    g_D = r_M((B − D) ∪ Y_D) − |B − D|.

Then

    max {|G − Y| : the order gives Y in N} = Σ_D (|D| − g_D).

Thus the sum is independent of the chosen perfect matching. Even
if Y is dependent in M the formula needs no further comparisons.
It is a worst case given just the prediction, not a lower bound on
optimisation. Information gathered while finding Y can rule out the
maximising order.

## Constructing the order

The upper bound follows from the [slot prediction theorem](SPLIT_ROUTES.md).
Labels avoiding D are precisely the closure of B − D, since the
fundamental support is the smallest subset of B spanning the label.

Visit the components in topological order, sources first. In D list
first Y_D and then the coordinate labels D − Y. Append all remaining
labels after the last component. A coordinate label in Y is matched
only to itself, so nothing is repeated.

At the start of D let P be the union of the earlier row blocks.
Every label listed so far is supported in P, and all coordinates of
P have appeared. Indeed a later row supporting an earlier matched
column would give a backward arc. Thus in M the earlier labels span
exactly the closure of P. In N all slots in P are full. The columns
Y_D have support in P ∪ D and match to their own slots, so N takes
them all and skips the subsequent coordinate fillers. This proves
the auxiliary answer is Y.

In M the gain from Y_D is exactly g_D. To see this, write
L = B − (P ∪ D). The set P ∪ Y_D is spanned by P ∪ D. Adding L
therefore raises its rank by |L|, since it does so even over P ∪ D.
Adding L to P gives the same increase. Subtract to obtain the formula.
After the fillers all coordinates of P ∪ D have appeared. Hence the
true scan takes exactly g_D of the predicted labels in **each**
block and ends with the claimed total error.

For represented matroids g_D is just the rank of a square diagonal
block. For abstract matroids the rank identity above replaces matrix
elimination.

## A structural parameter without weights or a prediction

Take an ordered list of disjoint nonempty row sets Dᵢ and disjoint
label sets Xᵢ with these properties.

* Xᵢ matches bijectively to Dᵢ.
* Every label of Xᵢ has support in D₁ ∪ … ∪ Dᵢ.

The price of the list is

    Σᵢ [q − r_M((B − Dᵢ) ∪ Xᵢ)].

**The maximum price is exactly the maximum number of missed winners
over all orders.** For one direction take the ordered components of
the prediction. For the other, complete the list by matching unused
rows to themselves at the end. An unused coordinate cannot have
been matched elsewhere. The same constructed order works block by
block even without strong connectivity.

Consequently a sparse fundamental graph with maximum price k gives
an expected O(n + k H log₂³(2H)) comparison solver by [sparse
matching](ADAPTIVE_BALLS.md) and [repair](../general/KEY_SEAL.md), H = 1 + log* n.
For fixed constants one can freely search over bases to minimise
this price subject to an incidence budget. There is no assertion
that such a sparse, low-price basis always exists. In particular the
[chain of singular pairs](SPLIT_ROUTES.md#global-rank-loss-one-arbitrarily-many-wrong-labels)
shows why replacing the sum by a single global rank loss fails.

[Regression](../../scripts/check_split_routes.py) checks the construction on 6,208
matchings in 640 small binary presentations, with exhaustive order
comparisons on 128 presentations. [Lean](../../LinearMatroid/SplitRoutes.lean)
checks the local gain identity in `diagonalGain`, taking C to be the
closure of P ∪ D and X to be P ∪ Y_D. The ordering and packing
arguments are written proofs.

[Live cycles](../exchanges/LIVE_CYCLES.md) keep exact local minors in place
of individual matching edges and bound error by a cycle hitting set.

[Routing local losses](DEFECT_ROUTES.md) pairs each wrongly predicted
label with a missing winner through a distinct unit of rank loss.

[Slot shortlists](../certificates/SLOT_LISTS.md) combine trimming and component losses without computing the full matching prediction.
