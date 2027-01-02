# Choosing the next releases after seeing the winners

[Solving on the shared pool](POOL_RELEASE.md) reduces the number of colours needed for linear cost at one parent.

The [smooth colour algorithm](SMOOTH_COLOURS.md) can answer a whole
level of adaptive requests in expected linear comparisons, **even
with arbitrarily many parents**. The budget is the sum of the
numbers of active rows. Each parent can freeze all its other rows.

Here is one use. After splitting, let each new winner nominate up
to ten rows for further investigation in its own child. Split again
on just those rows, with fresh pilots. Repeat a fixed number of
times and finish with all pairs among the last nominated rows in
each child. The comparison cost stays linear. A different option
lets one winner nominate a million rows if the others spend less.

The answers include the exact child bases, so the choice of new rows
can use all the exchanges actually made, including the identities
of displaced labels. This extends the previous fixed search tree.
It gives no guarantee that a useful next list can always be found.

## One round on an arbitrary collection

There are n distinct weight keys in one fixed strict order. At each
parent v take an arbitrary matroid on a subset of these keys, a
basis Bᵥ, and an active subset Vᵥ of that basis. Write

    Q = Σᵥ |Vᵥ|,      H = 1 + log* n,     P = ⌈H log₂³(2H)⌉.

In each parent, F(S) is the greedy optimum after contracting B − S,
excluding those contractions. Only subsets of V are used. Equivalently
contract B − V from the start. Choose any integer

    t ≥ max(4, P Q/n).

Independently at each parent run the [smooth experiment](SMOOTH_RELEASE.md)
on its active rows, with m = t⁴ colours, p = 1/m and b = tp. Use
one common pilot A **within** the parent. The outputs include

* the pilot optimum F(A) and every exact child F(A ∪ Tₗ), where
  Tₗ is the set of active rows of colour l,
* every singleton answer F(A ∪ {i}) for i in V.

**Cost on every fixed order, conditional on the whole request list**

    O(n log₂(2 + Q/n)) expected comparisons.

In particular there is no factor for the number of parents, the
size of their inactive bases, or the number of colours. There is no
ordinary optimisation oracle left to pay for. Only comparisons count.

To see this, pool each of the three repair batches in
[smooth colours](SMOOTH_COLOURS.md#two-ways-to-pay) across the parents.
The bounds for the training ranks, bought ranks and final count error
are respectively 8bQ, Q/t and 13Q/t in expectation. The latter
bound uses the triangle inequality **after** summing the local
predictions by key. The labels inside one training pool can differ
from those inside another. [Repeated-key repair](../general/KEY_SEAL.md)
therefore costs O(n + P Q/t) in total. All singleton nominations
together form at most Q minima requests on n keys, which gives the
logarithm. This argument also proves the more general bound

    O(n log₂(2 + Q/n) + P Q/t)                              (1)

for every t ≥ 4. Opposite priority directions can use separate batches.

## Follow the gains

At parent v form a residual child for S = A ∪ Tₗ by contracting
F(S) in the parent matroid. Keep B − S as the reference basis.
**Undo the temporary freeze of inactive rows** when forming this
child. Indeed B − S completes F(S) to a basis. Any further release
J in this reference yields exactly F(S ∪ J) − F(S) by the
[release identity](RELEASE_FOLD.md#the-comparison-information-survives).
Thus the next active list can even bring previously inactive rows
back into play. Alternatively, after contracting known winners one
can choose any new reference basis. This preserves soundness but
the old release identity then need not describe future answers.

The useful currency for paying for requests is

    Yᵥₗ = F(A ∪ Tₗ) − F(A).

On **every draw**, counting repeated winners in different children,

    Σₗ |Yᵥₗ| = Σₗ |Tₗ − A| = |Vᵥ − A|.                      (2)

This uses only monotonicity and the rank identity |F(S)| = |S|.
In particular, letting each occurrence sponsor at most d active
rows in its child gives Q_next ≤ d Q. Overlaps cost nothing extra.
The same conclusion holds with a total allowance d Q allocated in
any way after seeing the answers. The pilot itself can sponsor
requests once across the family. Giving all its winners an allowance
**in every child** instead can add m E|A| ≥ t |Vᵥ| charges.

Starting with Q ≤ n and fixed d ≥ 1, after j steps Q ≤ d^j n.
Formula (1) with a fresh suitable t each time gives total expected

    O(n (h+1) (1 + h log₂ d))

comparisons for h rounds followed by a final [batched pair search](TALL_TABLE.md)
on the last active lists. For that search temporarily contract every
inactive row, so the sum of the ranks of the tables is at most the
last Q. With d = 1 the bound is linear per round even for growing h.
Any extra comparisons used to prepare requests must be added. Conditional
bounds suffice because the next randomness is fresh. One can also
use a bound on expected Q at each depth by concavity.

The final search returns the union within each parent, not individual
pair answers. Along a path with unchanged residual reference convention,
a winner with witness J is covered whenever the cumulative releases
contain all of J except at most two rows on that path's final active
list. It may have been found much earlier. Other reported winners
are valid too.

## An example where following up matters

Take s blocks each isomorphic to the rank-three uniform matroid on
six labels. Use three reference rows per block. For a connected
example add one freely placed element to the direct sum, last in
the order. It is in a circuit with any basis and wins no projection.
The order of all other labels is arbitrary.

In each block a release of k rows gives the first k labels among
the available candidates. For the separation put all nonrows before
all rows. Every one- or two-row release then misses the third
nonrow in every block. Even a first smooth split typically misses
it. All three rows must land in the pilot or in a single colour
together with the pilot. With no pilot row the chance of this is
1/m², and the chance of any pilot row is at most 6b. The singleton
answers add nothing when the block misses the pilot. This bounds
the first split's child and singleton coverage of those third labels.

Now assign each block to **one** child having a winner from that
block. This always exists because every row has a colour. Activate
the remaining rows of the assigned block in that child. At most
two are left, so the final pair search releases the whole block
somewhere and gives all three winners, for every colouring and
pilot. Total final active volume is at most 2s. Asking every child
to finish every block would have used order ms rows for large t.

This illustrates the accounting. These blocks also admit easy
direct solutions. In a single large uniform matroid with expensive
reference rows even a cleverly chosen final pair adds at most two
positions beyond the largest child rank. The missing step for
general optimisation is a progress theorem, not the ability to
evaluate the requests.

## Overlapping groups

One can also replace the active rows at each parent by a list of
nonempty groups Gᵢ of rows, possibly overlapping. Colour the **indices**
and interpret a set of indices as the union of its groups. Write
D = Σ |Gᵢ| and K = Σ |Gᵢ|² across the level. The analogue of (1) is

    O(n log₂(2 + K/n) + P D/t).                              (3)

Indeed the increasing map on indices has empty initial value and
adding i increases its size by at most dᵢ = |Gᵢ|. The smoothing lemma
holds with q replaced by the sum of these bounds. In its first two
cases use |F(W)| ≤ Σ_{i∈W} dᵢ. In the last case, conditional on U,i,
there are at most dᵢ possible critical labels, each paying at most
one grid interval. Neither the intersection arguments nor the guard
uses uniqueness. The total child gain is at most D, since each group
is charged to just one colour. This gives the same count and sampling
bounds with D in place of Q.

It remains to compute the local reports F(A+i) − F(A). Each is a
basis problem of rank at most dᵢ after contracting the common winners
and keeping the required freezes. Predict any basis in each and apply
[batch correction](../batches/BATCH_CORRECTION.md) with sum of squared
errors at most K. This proves (3), including exact local answers.
For the next level the budget to control is K_next. Bounding D_next
alone would not justify linear cost.

In particular for **any fixed h** and a fixed list with K ≤ Cn,
the union of the optima on unions of at most h groups can be covered
by genuine winners with expected O_{C,h,ε}(n) comparisons plus
ordinary exact calls of total expected size ≤ εn. At each node
repeat the list, subtracting rows already released, and follow the
colour of one required group per level. Use the [paid accounting](SMOOTH_COLOURS.md#building-the-tree)
with D ≤ Cn per node, choosing t large enough given the number of
nodes and finishing after h splits. This gives full coverage in
place of the [earlier fractional guarantee](GROUP_COLOURS.md).
The paid calls matter here because repeating the whole list in
every child can exhaust the unconditional linear budget.

## When the lists have enormous overlap

There is a sharper version of (3) that keeps the original distribution
of the experiments. Count each row separately per parent. Write aᵣ
for the number of groups containing row r, and aᵣₛ for the number
meeting {r,s}. At b = t⁻³ replace D and K in (3) by

    D_b = Σᵣ min(aᵣ, 1/b),
    K_b = Σᵢ Σ_{r,s ∈ Gᵢ} (1−b)^aᵣₛ.

The inner sum uses ordered pairs including the diagonal. Thus even a
list with quadratic total incidence can be cheap.

* A sample of indices of rate at most cb, c ≥ 1, covers at most
  cb D_b rows in expectation by a union bound capped at one.
  This pays for the training ranks and both intersection cases.
* A row contributes at most aᵣ child gains and contributes none if
  covered by the pilot. Its expected charge is at most
  aᵣ(1−b)^aᵣ ≤ min(aᵣ,1/b). The same estimate works conditional on
  the grid index. For the second moment calculation of the pool
  estimator use Cauchy–Schwarz on the **random** pool size and
  total gain before substituting their expectation bounds.
* In the critical case conditional on index i being in the test,
  the other indices enter U independently at rate 4b. The critical
  labels for i number at most the rows covered uniquely by i in U.
  The distribution of U still does not depend on the grid index.
  Summing the conditional expected bounds over i gives
  Σ_{r:aᵣ>0} aᵣ(1−4b)^(aᵣ−1) ≤ D_b. Indeed the probability of exactly
  one hit among aᵣ trials is at most one. This proves the grid charge
  with D_b even though the cost of a single group can be large.
* For local correction, the rank needed for i is the number of
  its rows outside the pilot union. The expected sum of squares
  is at most K_b because both r and s must escape the pilot.
  Use concavity for the logarithm in batch correction.

For example take t = 4P and Θ(n) groups, each with one distinct
private row and the same core of ⌊n/t³⌋ other rows. Then D_b = O(n).
Only the private diagonal terms of K_b avoid a factor at most
exp(−Ω(n/t³)), so K_b = O(n) too. This gives linear expected cost
with Θ(n²/t³) incidences. If only coverage is wanted one could
instead release this particular core once up front. The calculation
explains why the random pilot already suffices.

## Checks

[Lean](../../LinearMatroid/ActiveRelease.lean) proves the rank-to-count
identity, (2) for arbitrary partitions, the geometric budget induction,
and monotonicity and the one-group size charge for overlapping lists.
The sampling estimates, comparison algorithms and example above are
written arguments. See also the [smoothing checks](SMOOTH_RELEASE.md#checks).

[Finite checks](../../scripts/check_active_release.py) exercise the residual identity
on all release pairs for one basis and order in each of 2,053 rank-three
families on six labels, and sample overlapping group lists. They use
direct greedy scans in place of the comparison algorithms.
