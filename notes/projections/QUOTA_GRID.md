# Hidden uniform blocks with arbitrary quotas and sizes

The common denominator in [two sampling rates](UNBOUNDED_UNIFORM.md)
can be removed. Different parts of the matroid can use different
numbers of copies. The approximation needed is in **units of copies**.
An ordinary nearest-grid rounding can lose half a copy per label,
which is too much.

Use exactly the [sorted sample model](../prediction/FLAG_SAMPLE.md).
In any matroid with n ≥ 2 labels take an ordered partition into
blocks X. Contract previous blocks and restrict to X to get rank r_X.
Write g = |X| and choose any integer quota 0 ≤ a ≤ g. Require a/g
nondecreasing. Pay

    e_X = r_X(X) + a − 2 min_{S ⊆ X, |S|=a} r_X(S)

on each block and one per label deleted to leave the true order
visiting blocks in sequence. Deletions do not change ranks. Write h
for the minimum total. The local charge is the worst Hamming error
of selecting the cheapest a instead of local greedy, over all orders
of X. As in the original model, one may also pay one for an
exceptional singleton at any intervening fraction of denominator
at most n, preserving monotonicity. Count these singletons among
the removed labels in Sections 1 and 2 and assign their selection
bits by the original singleton slice when comparing orders.

**Theorem (written proof).** With H = 1 + log* n and F = H ⌈log₂(2H)⌉²,
there is an exact Las Vegas algorithm with expected comparison bound

    O(n + F¹²⁰⁰ h).

In particular h ≤ n/F¹²⁰⁰ gives expected linear comparisons. Only
the unweighted matroid is supplied. All structural work is free.
Use strict cheap-first orders with public tie breaks. The power is
chosen for transparent accounting and is enormous. This improves the
asymptotic linear regime compared with paying powers of log n.
There is still a hypothesis on the order, even though there are no
restrictions on block sizes or quota denominators.

## 1. Partition by approximate fractions without comparisons

Fix a witness of cost h. Write ρᵢ for its block fractions. Compute an
unweighted description minimising the sum of local charges alone,
ignoring order deletions. Its fractions σᵢ obey

    Σ |ρᵢ − σᵢ| ≤ 6h

by the [level merge](../prediction/FLAG_SAMPLE.md#1-two-estimates-from-interleaving-the-descriptions).
Put D = F³⁰⁰. Partition [0,1] by a uniformly shifted grid of mesh
1/D². Use half-open cells intersected with [0,1], retaining 1.
Finite randomness suffices. Multiply by D², add the same uniform
multiple of 1/n! in [0,1) and take floors. Each label lands in the
wrong cell with probability at most D² |ρᵢ−σᵢ|, since both fractions
have denominators at most n.

The public cells are defined by σ. In analysis remove all misplaced
labels, exceptional singletons and order deletions. Their total t has E t ≤ (1+6D²)h.
The surviving labels visit public cells in order. Form the public
cell matroids by contracting all earlier cells and restricting to the
current cell. Their direct sum agrees with M up to 2t membership
bits on the actual order, by stable grouping and [inversion
matching](../exchanges/INVERSION_MATCH.md).

For each occupied cell pick a rational point x of that interval.
Use integers 0 ≤ p ≤ q ≤ D, q positive, with |qx−p| < 1/D.
Indeed sort the D+1 fractional parts of jx, 0 ≤ j ≤ D, into D
equal bins and take the difference of two indices in the same bin.
Reduce the fraction. No input keys are involved.
[Lean](../../LinearMatroid/QuotaGrid.lean) proves existence for rationals.
For every true fraction ρ in this cell,

    |qρ − p| ≤ 2/D.                                               (1)

If g ≤ F⁴, then |qa−pg| < 1 forces equality, so q ≤ g by reduction.
In particular every original block in a cell with q > F⁴ has size
greater than F⁴. This observation will keep large multiplicities out
of the more expensive reconstruction.

## 2. Stability under wrong cell assignments

Within each public cell consider hidden blocks Y obtained by keeping
the surviving labels of each X in the true cell, in original block
sequence. Drop empty remnants. Append all removed labels assigned to
the cell as singletons of quota zero. Give Y quota a' = min(a,|Y|).
The actual order within cells respects this new description after
deleting the appended labels.

Write e'_Y for the worst selection error in these new slices of
the public cell matroids. Then

    Σ e'_Y ≤ h + O(t).                                             (2)

Choose orders on all new blocks simultaneously attaining their
worst errors. Concatenate in cell and block order. Compare with
the true description using these same orders inside the original
blocks, placing removed labels last within each original block.
The two orders agree after removing t labels. Their greedy masks
therefore differ in at most 2t bits. Both greedy masks are for M
because the new cells also occur in sequence. The two proposed
selection masks agree on all surviving labels by clipping, and
the old selection mask has at most h errors. This proves (2).
Trying to charge every individual prefix change could pay for the
same removed label repeatedly.

For each cell j let tⱼ count appended labels and put

    Eⱼ = q(tⱼ + Σ_Y e'_Y) + Σ_Y abs(qa' − p · |Y|),

where the sums run over the new blocks. Let E = Σⱼ Eⱼ. Removing r labels increases
this last discrepancy by at most qr since both amounts fall by
between zero and qr. Each singleton costs at most q. Thus

    E = O(n/D + D(h+t)),     expected E = O(n/F³⁰⁰ + F⁹⁰⁰ h).       (3)

The algorithm never computes E. The rest of the argument conditional
on the grid gives expected cost O(n + F³⁰⁰ E) and finishes exactly.
For neatness use N = n + F³⁰⁰ E in the estimates. All bounds below
are totals over cells, not per-cell additive overheads.

## 3. A release with a rounded quota

We detail the changes to [Section 1 of two sampling rates](UNBOUNDED_UNIFORM.md#1-a-release-shadows-uniform-selection).
Inside one cell write g,a for the new size and quota. Use the cell's
p,q throughout. Choose f by minimising distance from constant p among
sums of q bases of the cell matroid. For a release S define nominal
counts z by putting p on every frozen label and filling the first
p |S ∩ Y| released clones on each block Y, cheapest labels first
with q consecutive clones per label.

The counts c from the real q-copy release with f satisfy

    ‖f−p‖₁ + ‖c−z‖₁ = O(Eⱼ)                                     (4)

uniformly in S and with an absolute constant. To see this for either
target (constant p or z), first change |qa−pg| units in a block to
give total qa, respecting the bounds zero and q. This is always
possible. Distribute the resulting integer counts cyclically among
q colours to get size-a sets. Turn each into a local basis at cost
at most e'_Y. Concatenation gives feasible witnesses, proving the
forecast bound. For z fix the repaired frozen entries and optimise
the released entries locally. The nominal released answer is a
prefix of the clone list. Greedy maximises hits on that prefix with
the same total as the repaired witness, so the error does not grow.
The local solutions concatenate to the grouped global release by
the tight trace argument in the linked proof. Moving reservations
to f costs O(Eⱼ) clone moves. Restoring the real order costs at
most q tⱼ moves. Each changes at most two bits. This proves (4)
and also gives the same estimate in grouped order for arbitrary
internal permutations.

The singly hit block estimate there is now O(Eⱼ). Indeed at s seen
labels the scaled increment is at most q max(0,a−s)+q e'_Y.
The fresh nominal mass covers it up to q e'_Y + |qa−pg|.
For a singly hit interior block (0 < p < q), a proper nonempty split
still saves one unit after allowing this discrepancy, since

    q max(0,a−s) + 1 ≤ p(g−s) + max(0,qa−pg).

This is [checked in Lean](../../LinearMatroid/QuotaGrid.lean). Total
nominal mass differs from q times rank by O(Eⱼ). Apply (4) in the
two sweeps. Tight atoms still have at most one released label each.

## 4. The dense pilot handles every large-denominator cell

If p is zero or q, predict the corresponding constant bit on the
whole cell. The quota discrepancy alone pays for all disagreements
with block selection. In the other cells use the dense pilot at rate
1/F as in [Sections 2–3](UNBOUNDED_UNIFORM.md#2-predict-the-effect-of-releasing-each-label-alone).
For this pilot and the sparse one below solve on m released keys
by the [repeated-key bound](../packets/PACKET_RATE.md) at rank at
most qm. Since q ≤ F³⁰⁰ this is O(m F) uniformly, even in the
large-denominator cells. The shared extrema decoding costs expected
linear comparisons in total, using transfers of one unit per test,
without expanding the set of queries by q.

The ideal sign for an inserted label with l other sampled labels in
its block, of which i are cheaper, is the sign of pl−qi. The expected
number of incorrect signs at rate δ is O(E/δ) by (4) and conditioning
on the label's inclusion coin. Constant predictions for noninterior
entries of f affect only O(E) additional labels in interior cells.
For blocks with g ≥ F³ the dense sign predictor therefore makes
O(n/F + F E) expected errors in total. The sampled prefix estimate
in the linked proof uses p/q in place of a/g. The change in conditional
mean on a sample of size l is at most l |p/q−a/g|, which after averaging
and dividing by the sampling rate adds at most |pg−qa|/q per block.

In cells with q > F⁴ this finishes prediction. A surviving block of
size below F³ there must have lost at least half its original labels,
so charge its full size to t. Appended singletons also cost at most t.

## 5. Smaller denominators and the cost of the extra copies

It remains to handle interior cells with q ≤ F⁴. Use the sparse
pilot of rate F⁻⁵. Keep the labels with zero sign and interior f
as R in each cell. Just as in [Section 3](UNBOUNDED_UNIFORM.md#3-two-pilots),
except for O(n/F + F⁹ E) labels in expectation, blocks of size at
most F⁴ survive intact. The expected volume of residual fragments
larger than b = F⁷ is O(F⁵ E + n exp(−Ω(F²))). The ideal zero
test still specifies just one sample gap regardless of q.

Run [the fragment decoder](UNBOUNDED_UNIFORM.md#4-recover-the-fragments-by-releases-confined-to-r)
separately in these cells with k = F¹⁴ colours instead of F¹⁰.
Here are the full changes to its estimates. Useful fragments have
size at most b and contain neither a mismatch fᵢ ≠ p nor an order
deletion. Write u for the total number of other residual labels.
Then 𝔼[u] = O(N/F²⁹⁰) by the fragment tail and E ≤ N/F³⁰⁰.
In these estimates E in formulas without brackets denotes the
deterministic discrepancy budget conditional on the grid.

* For S ⊆ R let v count pairs released together inside useful
  fragments. The absolute forecast error on all labels is
  O(Eⱼ + q(uⱼ+v)) by (4). Use sparse count repair on the released
  keys only. In one random colouring the expected sum of v is at
  most nb/k. Thus the expected cost for 100 colourings is
  O(n + F(k E + F⁴(k 𝔼[u] + nb/k))) = O(N). The expected number of
  missing edges within useful fragments is at most
  O(k b² E + nb(2b/k)¹⁰⁰) = O(N/F²⁷⁰), by the singly hit estimate.
* For the isolated-mark release at rate 1/(4d), d = 100k, expected
  collisions are at most that missing-edge bound. Encode the full
  vector centred on f with deviation probability F⁻³⁰⁰ per coordinate
  and uniform alternatives. The expected negative log mass is
  O(N/F²⁶⁴), including the factor q ≤ F⁴ on the collision bill and
  O(log(2F)) bits per deviation. As in the fragment proof, apply
  the entropy estimate conditionally in each cell and add the bounds.
  The expected volume in atoms larger than 2d is O(d⁴ N/F²⁶⁴)
  = O(N/F²⁰⁸). The expected number of split useful fragments is
  O(d³(E + N/F²⁶⁴)) = O(N/F²²²).
* In the last release take at most one label per small atom with
  marginal probability 1/(2d). The expected collision count is at
  most b² times the split count, hence O(N/F²⁰⁸). Expected negative
  log mass is O(N/F²⁰²). Both post-colouring solves fit O(N).
  In the [local oracle on reserved copies](UNBOUNDED_UNIFORM.md#5-the-local-rank-oracle-must-include-reservations)
  the expected maximum matching size across small groups is now
  O(F⁴ d³ N/F²⁰²) = O(N/F¹⁵⁶). Include all clones in large atoms in
  the cover at expected cost O(F⁴ N/F²⁰⁸).
* Localisation and simultaneous internal permutations use (4) in
  grouped order. Adding copies of order deletions costs at most E.
  Exclude groups touching bad labels or split fragments. Multiplying
  the resulting group count by 2d gives at most
  O(d(N/F²⁹⁰ + b N/F²²² + E + N/F¹⁵⁶)) = O(N/F) labels in
  expectation. The nominal rank increment on s labels of a recovered
  fragment Y remains min(qs,p|Y|). It has strict slack on every
  proper nonempty subset, so the same tight-set decoder applies.

Override the dense prediction on recovered fragments of size at most
F³ by linear selection of the cheapest floor(p|Y|/q) labels. For
intact blocks the rounding error relative to a is at most |pg−qa|
since a is integral. For g > F⁴, even an arbitrary override within
the one short fragment costs at most g/F. Thus the total expected
membership error against the hidden selection masks is O(N/F).

Moving back to actual greedy, charge the new defect sum and appended
labels directly to E, and
charge the change between grouped cell order and actual order to
2t. Both are O(E). Repair the final mask on M by [sparse count
repair](../repair/PRICE_ROUNDS.md). Total conditional expected cost
is O(N). Averaging (3) gives the theorem, even on grid shifts with
many misplaced labels.

The probability, rank and complexity arguments are written proofs.
[Lean](../../LinearMatroid/QuotaGrid.lean) proves the rational
approximation, clipping bound and rounded split saving. The original
linear-comparison question remains open for orders without a
low-defect description.
