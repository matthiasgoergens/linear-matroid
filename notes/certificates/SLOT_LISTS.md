# Shortlists for a fundamental matching prediction

Fix any reference basis B of any matroid M on n labels
(n ≥ 1, with arbitrary weights in strict order). Give each b in B
a job with private fallback b. A real item x outside B is eligible
at b precisely when B−b+x is a basis. All structural work is free.

Two costs matter. Both refer to the **full untrimmed assignment
optimum** Y, which the algorithm need never compute. Fix any
assignment witnessing Y. Call the matched real edges switches.

* **Positions.** For a switch bx count how many eligible real items
  at b are cheaper than x and how many adjacent fallbacks at x are
  dearer than b. Let p be the smaller count. Write e(t) for the
  number of switches with p ≥ t and W for the sum of p.
* **Rank loss.** Draw an arc i → j if the item assigned to j
  is eligible at i. For each strongly connected component D let
  Y_D be its assigned items. Put

      Δ = Σ_D [|B| − rank_M((B − D) ∪ Y_D)].

Write H = 1+log* n, L = ⌈H log₂(2H)⌉ and P = L(1+log₂ L).

**Theorem.** For any integer t ≥ 1 an exact Las Vegas algorithm
takes expected

    O(n log₂(2+t) + P (Δ + e(t)))

weight comparisons on this order. One algorithm without advice
achieves the minimum of this bound over t and all witness assignments,
capped at O(nL). In particular,

* Δ + e(O(1)) = O(n/P) suffices for linear comparisons.
* Δ = O(n/P) and W = O(n) suffice for O(n log₂(2+log* n)).
  In the assignment problem itself Δ is zero. A linear number of
  edges induced by the switched jobs and chosen real items suffices
  for W = O(n), regardless of the original graph size.

## Proof

The fundamental matching relaxation admits every basis of M.
Indeed the support of each item in B spans it, so any subset of
a basis has at least its size in neighbours. By the
[slot-packing theorem](../adaptive-tests/SLOT_PACKING.md), Y differs
from the true optimum in at most 2Δ bits. This step is essential.
A transversal assignment can be dependent in M.

Learn the two [shortlists](SWITCH_LISTS.md) of length t at every
vertex, always keeping the fallbacks. Compute the optimum Z on
their union. Exactly e(t) witness edges are absent. Therefore

    |Z △ G_M| ≤ |Z △ Y| + |Y △ G_M| ≤ 2 e(t) + 2Δ.

Repair Z directly in M using [one prediction](../repair/SAMPLE_POTENTIAL.md)
and the [general solver](../general/FUTURE_TREES.md). There is no
need to identify the errors or to repair the assignment separately.

The two [selection batches](../batches/BATCH_SELECTION.md) cost
O(n log₂(2+t)) expected comparisons. With at most n(t+1) retained
edges the sum of logarithmic degree tolls over both shores is
O(n log₂(2+t)) by concavity. The [assignment solver](../adaptive-tests/ADAPTIVE_BALLS.md#unions-with-strongly-base-orderable-operands)
thus costs O(n log₂³(2+log₂(2+t))), absorbed by the list cost.
Fresh coins after trimming suffice on every resulting graph.

For unknown t try t = 2^(2^j), j starting at zero, stopping each
attempt after C n 2^j comparisons. At the first j with n 2^j at
least the best displayed bill (without its big-O constant), the
list log is O(2^j) and e(t) can only have decreased relative to
the minimiser. The same holds thereafter. Choose C large enough
for conditional failure probability at most 1/4 by Markov. Costs
double, so both the initial sum and the expected remaining bill
are of the required order. Cap actual list lengths at n and
interleave the general solver comparison by comparison. Only a
completed exact answer can stop the race.

Finally t e(t) ≤ W. Choose t = ⌈P⌉ for the second corollary.
Both sets counted at each switch lie inside the changed submatrix
by the two direct improvements in the shortlist proof. Thus W
is bounded by the number of induced edges, even just by summing
the row counts.

## Triangular certificates and examples

If dropping q switched pairs leaves a unique perfect matching
on the remaining switched vertices, Δ ≤ q. Indeed the surviving
arcs between distinct matched pairs are acyclic. Within each
original component D process surviving pairs in topological order
over the exterior B − D. Each column adds a rank. Its own row
is absent from the supports of all earlier columns and from the
exterior, but belongs to its own support. Hence earlier columns
and exterior lie in the closure of B minus that row, while the
new column does not. Private fallback pairs contribute no loss.
Sum the bounds over the original components. A component can also
have zero loss with many cycles.

For example take a binary representation with identity basis and
an additional column x_j supported on rows 1 through j. Place
x₁ through x_r in that order before every fallback. The diagonal
is the unique full real matching. Every row sees its assigned
column first, so t = 1 works despite Θ(r²) induced edges.

For the opposite issue take identity rows and two identical real
columns supported on both rows, all real items cheaper than both
fallbacks. Full lists recover both real items, but M needs one
fallback. Direct sums make this discrepancy linear even at constant
degree. Increasing t cannot remove this source of error.

[Lean](../../LinearMatroid/SlotLists.lean) checks the triangular
rank gain given separating sets, the defect bound per block, the
position tail inequality and the distance transfer assuming the
two input error bounds. The assignment, SCC and expected cost
arguments are mathematical proofs.

**Open.** Can one reach O(n) for W = O(n) and Δ = 0? If the
individual positions and the cheaper end to query were supplied,
one could allocate p+1 slots at that end of each switch. The
difficulty is discovering the budgets without repeated full scans.

[Copying membership](../prediction/COPY_CUT.md) reaches linear
comparisons for a sparse active switched submatrix with high
nonzero active degrees. It uses a menu of masks instead of guessing
the list lengths.

[Hidden competitors](HIDDEN_SLOTS.md) can be bypassed by a sampled
assignment with unequal capacities before the two shortlist batches.
