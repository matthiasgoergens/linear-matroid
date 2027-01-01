# Fixed forecasts can miss almost every label

[Replaying imperfect packet decisions](../packets/PACKET_REPLAY.md) gives exact optimisation from one preparation, charging additive error while keeping every retired label in the matroid.

[Private forecasts](PRIVATE_FORECAST.md) can vary with the target.
Can we draw them using just the unweighted matroid? Even allowing
global price cuts, many pivot rounds, both orientations and **all**
the extra answers from pivoting, the following strategy can stall
on a connected nested matroid.

Take b blocks of b labels, n = b², with b a large multiple of 8.
The first i blocks together have upper quota ib/2. These are the
only constraints. The matroid is connected. In a basis taking half
of each block one can swap a selected element with any unselected
one in the same or a later block, making the fundamental graph
connected. Use a true order concatenating the blocks in the given
order, with independent uniform permutations inside. The optimum
takes the cheaper half of each block.

## Scope and bound

Fix any menu of M ≥ 1 whole-ground-set orders before seeing the
permutations. It can include all private lists for all targets.
Allow P ≥ 1 phases. In each phase:

* Cut the remaining labels into arbitrary consecutive cells in true
  price order and use their slice minors. Even give these cuts for
  free. Allow C internal boundaries in total across all phases.
* In each cell use any menu orders restricted to the cell to form
  greedy bases. Run arbitrarily many [private searches](../projections/TARGET_PIVOTS.md)
  from these bases or their dual complements, each making at most
  k swaps. Also allow a final extremum query after k swaps.
* Retire any labels certified by these extrema, including collateral
  winners and losers. Freeze them before the next phase.

Choices can depend on past results. We count only direct extremum
certificates, including all incident tests at any visited basis.
Allow arbitrary legal swaps along the way. We do not allow arbitrary
new forecasts based on the transcript or retirement by other means.

Set w = 32(k+1+ceil(log₂(nM))). If Pw ≤ b/16, with probability
at least 1−1/n the number of distinct labels retired is at most

    Cb + 2Pwb.

For example M polynomial and P,k,C polylogarithmic leave a
1−o(1) fraction unresolved. The same holds in expectation on
some fixed input for any random choice of menu independent of
prices, by averaging. This is a limitation of how these searches
generate certificates. It gives no lower bound on comparisons
for unrestricted optimisation or even for processing their full
transcript.

## Simultaneous witnesses

Include reversals of all orders for the dual. In each block consider
both directions of true price. In each direction take the P disjoint
successive strips of w labels from that end. For each order restricted
to the original block call its last quarter the tail.

Except with probability at most 1/n, **every** strip contains more
than k members of **every** tail. For a fixed test reveal just its w
positions. Conditional on the past the next tail probability is at
least 1/8, since w ≤ b/16. Thus for the hit count X,

    E 2^(−X) ≤ (15/16)^w ≤ 2^(−w/16),
    Pr[X ≤ k] ≤ 2^(k−w/16).

Union bound over at most 4bPM tests gives the claim. There is no
conditioning on how the algorithm cuts or retires.

## Why a strip protects everything behind it

Ignore every block ever split by a cell boundary, at most C blocks.
Inductively in each remaining block, only positions in the outer
s−1 strips at either end can have retired before phase s. In
particular the two current strips are intact.

Work in the current cell in either orientation, with the corresponding
true and forecast orders. The surviving block labels are clones
(permuting them preserves the matroid). After contracting all earlier
cell labels and restricting to the block, they form a uniform
matroid of rank r ≤ b/2. Here 'earlier' means earlier in this same
cell before the block. Indeed the slice rank counts the surviving
true winners there by greedy, and symmetry makes the slice uniform.
In the dual the winners are the original losers and the slice order
reverses, so the same argument applies.

Consider a fundamental cocircuit minimum y in this block. Write D
for the current basis, j for the queried row and H = D−j. Then H
does not span y but spans every cheaper label. Fundamental circuit
maxima are covered by the dual argument. Suppose y lies beyond
the current cheap strip. Every member of that strip belongs to H:
if absent, transposing it with y fixes H and would make y spanned.

By the witness property some such tail member was already selected
in the initial greedy basis, since at most k elements have entered.
By clone symmetry greedy selected a prefix within the live block.
Consequently the surviving first three quarters of the forecast
block were all initially selected. At most 2Pw positions are
missing and at most k+1 initial selections are absent from H.
Thus H contains at least

    3b/4 − 2Pw − k − 1 ≥ b/2

block labels. It also spans all earlier labels in the cell. The
uniform slice now implies that it spans y, a contradiction. This
proves the induction in both orientations and the count follows.

## What changes the outcome

One linear preparation suffices on these inputs. Select the cheaper
half **locally in each public block** and place those labels first
in a new forecast. Their union is exactly the optimum, verified by
one batch of extrema. On other orders verification remains safe.
A global median split alone solves a single balanced uniform
matroid, which explains why the example needs many blocks.

[CloneForecast.lean](../../LinearMatroid/CloneForecast.lean) proves
the central spanning contradiction from the uniform slice,
clone symmetry implication, prefix and cardinality hypotheses.
The probability, slice and phase arguments are written proofs.
