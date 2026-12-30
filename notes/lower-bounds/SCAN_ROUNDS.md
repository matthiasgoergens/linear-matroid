# How many times must we choose new scans?

[Choosing all scans in advance](../general/SCAN_ADVICE.md) can cost
n log n in their component bound. Does it suffice to choose a second
collection after reading the first? Already two rounds can require
n log log n. Three can require n log log log n. In each case one
further round suffices on the hard distribution.

## Statement

Fix R ≥ 1 and 0 ≤ δ < 1/2. There are binary matroids on every
sufficiently large even n, supplied as two disjoint bases, and
priors on strict orders with the following property. In R adaptive
rounds, producing **any mask** whose expected Hamming error from the
minimum basis is at most δn requires expected charge

    Ω(n log⁽ᴿ⁾ n).

Here log⁽ᴿ⁾ means R iterations of binary log. This includes
rank-sized prediction with n/96 expected misses. On the promise
these charges are tight even for exact answers, and R+1 rounds of
ordinary comparisons suffice with linear total charge.

There is a growing-round version. With expected linear charge,
exact algorithms require at least (1−o(1)) log* n rounds in
expectation. For fixed δ as above they require at least
(1−2δ−o(1)) log* n rounds. The hard priors can depend on n and R.

In one round specify any collection of the following reports using
earlier answers and private randomness. Reports may overlap freely.

* **Local scans.** On s labels give a public function per label of
  its set of predecessors within the report. Supply any partial
  order guaranteed true at this history. Return all the values.
  Let a be the largest number of disjoint legal sensitive adjacent
  swaps on a single extension of that order. Charge s times the
  binary length of a, zero if a = 0. This includes the individual
  components of [greedy changes](../general/CHANGE_SCAN.md), with
  the component bound charged separately for each occurrence.
* **Rank partitions.** On s distinct labels request any ordered
  buckets of prescribed positive sizes gᵢ summing to s, with no
  order inside buckets. For at least two buckets charge

      s + Σ gᵢ log₂(s/gᵢ).

  One bucket is free. This permits very uneven cuts, for example
  the sorted first √s items and the unordered remainder at linear
  charge. A comparison has constant charge in either model.

Only report outputs go to later rounds. In particular a report
can use arbitrary internal adaptivity. Its internal comparisons
are not separately returned. These are **charge bounds**, not
bounds on unrestricted comparisons. For example a single greedy
report always suffices if we ignore the charge. For rank partitions
the charge is within constants of the standalone worst-case
comparison complexity. Recursively select a cut nearest half by
volume, isolating a bucket containing the midpoint by up to two
cuts. Each continuing part at most halves. Conversely there are
s! / ∏ gᵢ! outputs, whose log is at least the sum above minus O(s)
by the factorial bound, and the comparison graph on a correct
leaf must be connected for a nontrivial partition. Otherwise
whole connected components can trade places. This interpretation
does not assume sums of standalone lower bounds apply when
comparisons are shared.

## How much can one report uncover?

Use a collection of disjoint, contiguous parent intervals with
known labels and order between intervals. All other labels have
known positions relative to them. Each parent independently hides
a division into consecutive children of size 2b, plus boundary
labels in prescribed positions. Given the layout, children's
internal orders are independent. Suppose any two fixed labels
share a child with probability at most 1/p, with

    D = bL,    w = 2^D,    p = w⁴

for a positive integer L. The layouts are still fresh when the
reports of this round are fixed.

After exposing the layouts, project the full order to the s labels
of a report. Call a child active if varying its projected internal
order can change the answer, using all orders consistent with the
report's partial order and the exposed blocks. For a rank partition
use all internal orders. This is a public test, independent of the
actual interiors. In particular it is safe to overcount by allowing
orders of zero prior probability. Each output at a label uses only
the earlier **set**, so its value outside the child is unchanged.
The blocks are intervals in the projected order. Internal extensions
can be concatenated independently since all cross-block constraints
already point forward.

Write X for the number of active children across **all** parents.
Every active child contains a pair of report labels. Thus

    E X ≤ s²/p.

If s ≤ w², this already gives D E X ≤ s. Assume s > w².

* For a local scan, X ≤ a. In each active interval some adjacent
  legal swap changes the output, by connecting internal extensions
  with adjacent swaps. Choose one witness in each interval. They
  work simultaneously since every earlier block contributes a
  fixed set. If the binary length q of a is below D, then
  D X ≤ D w ≤ w² ≤ s. Otherwise D X ≤ q s. Constant reports
  require no exposure.
* For a rank partition an active child must straddle a bucket
  boundary in the projection. Since the intervals are disjoint,
  each cut counts at most once. Call a bucket large if its size
  is at least s/w. At most 2w cuts touch a large bucket. Every
  remaining cut can be assigned a distinct label of a small
  bucket. Each such label contributes at least D to the entropy
  sum. Thus D X is at most twice the charge.

Reveal every active child's full interior. Union bounding over the
reports, the expected number of labels revealed this way is at most

    4 (total charge this round) / L.

There is no multiplier for the number of parents. This is the step
that allows even one global report to span unrelated subproblems.

## The prior and the lower bound

Start with a parallel pair, with its orientation an independent
fair bit at every leaf. At height j ≥ 1 let b denote the previous
side size (half the label count). Use the
[two-dimensional lattice lift](LATTICE_ROUNDS.md#a-two-dimensional-lift-with-explicit-constants)
with p = 2^(4bL) and h = 16L(j+1)². The new side size is

    b' = 48 h² b² p³.

The public representation is [I | A] with A invertible binary.
Recall the properties of this lift. Every slope t from 1 to p
partitions all but a 2/h fraction into children, each a copy of
the previous matrix after contracting earlier blocks. Each pair
of labels is in a common child for at most one slope. Unused rows
go first, unused columns last. The order of children is public
given t. Greedy takes all unused rows, solves each child on its own
internal order, and takes no unused columns. Choose fresh independent
uniform slopes in all nodes. Repeat roots to fit n and pad with
publicly ordered parallel pairs.

Start with all roots clean. In a round first fix the reports.
Expose the slopes of the clean parents, discard the boundary labels
and expose the active children as above. One may even give these
exposures to the algorithm. All replies are determined without any
internal data from the remaining children. Thus these children are
clean for the next round, with their original independent laws.
This induction uses only the conditional distribution on the
current history, so it covers random algorithms and variable charge.

After R rounds the expected number of labels outside clean leaves
is at most

    padding + n Σⱼ 2/hⱼ + 4 E Q/L,

where Q is total charge. The sum is O(1/L). Each clean pair still
costs one expected wrong membership bit, whatever mask is returned.
This proves Ω(nL) when L tends to infinity and padding is o(n).

For the expected round claim, truncate at R and pad early stops
with empty rounds. Conditional on the final exposure, the early
stop event is known and the clean signs are still fair. Hence

    Pr[stop by R] ≤ 2δ + padding/n + O(1/L) + 4 E Q/(nL).

This also covers algorithms that return a mask of varying size.

## Fitting the construction and decoding it

Let T₀(x)=x and Tⱼ₊₁(x)=2^Tⱼ(x). With b₀=1 the sizes satisfy

    128L bⱼ ≤ Tⱼ(128L).

Indeed log₂(128L b') ≤ 128L b by the displayed size formula,
using j ≤ b at the lift and log₂(j+1) ≤ b. Induct. For fixed R
take L = floor(log⁽ᴿ⁾ n / 256), giving b_R = o(n). For the growing
version take L = log* n rounded up to an integer and

    R = log* n − log*(128L) − 2.

Here log* counts iterations down to at most one. The tower bound
gives b_R ≤ T_{log* n − 2}(1) whereas n > T_{log* n − 1}(1).
Thus padding is negligible and R = (1−o(1)) log* n.

To decode one known node, write B=4b as in the lift. For every
u from 1 to p compare the two identity rows at coordinates

    (B, Bp),     (0, Bp + 2Bu − 1).

These have residue zero. Both are used in distinct children for
every slope by the margins in the lift (h ≥ 4). The first is
earlier exactly when its score 2tB + Bp exceeds Bp + 2Bu − 1,
that is, t ≥ u. One batch therefore identifies t. Do this in
parallel on all known nodes of one height. Total charge is O(n)
since the per-label charges sum to at most a constant times
Σⱼ pⱼ/bⱼ, bounded by the size formula. One final batch compares
the leaf pairs. To save that last round, sort every height-one
node in the Rth round with a single rank partition per node.
Its log size is O(L), giving O(nL) charge on the promise.

## Checks

[Lean](../../LinearMatroid/ScanRounds.lean) checks the decoder
threshold, conditional damage inequalities for both report types
and rescaling to label counts. [LatticeRounds](../../LinearMatroid/LatticeRounds.lean)
checks the supporting score and collision identities. The exposure
induction, combinatorial packing, geometric construction and tower
bounds are written proofs. [Lattice tests](../../scripts/check_lattice_rounds.py)
verify decoding against explicit blocks and binary greedy runs.
[Report tests](../../scripts/check_scan_rounds.py) compute the
packing maximum by subset dynamic programming and test overlapping
projections across two parents.
