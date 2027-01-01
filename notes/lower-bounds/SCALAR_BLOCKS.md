# Polynomial startup cost on strictly balanced binary matroids

For **every** fixed advantage δ in (0,1/2) and fixed flat-prefix
parameter d, there are binary matroids on N labels with all the
[flat game promises](../prediction/FLAT_GAME.md) where one membership
prediction of one's choice with success at least 1/2+δ takes

    Ω((N/log N)^c) expected comparisons,    c = c(δ,d) > 0.

Without the small-slack requirement, c = 1/6 works at 90% success.
At sufficiently high constant confidence depending on ε > 0 we can
get Ω(N^(1/4−ε)). This strengthens the direct
[binary affine-fibre bound](HIDDEN_FIBRES.md). The lower bounds
allow randomisation, adaptive stopping and full knowledge of the prior.

The key is to **keep the copies of a label together in the weight
order**. This transfers the comparison problem over a growing field
to a binary matroid. One change of coordinates handles strict balance.
The whole argument concerns startup. On some of these examples almost
the entire ground set can be predicted for about the same price.

## Restriction of scalars

Take any vector matroid M represented over F = GF(2^t), on n labels.
View its ambient space as a binary vector space. Replace each column
v by the t columns

    β₁v, …, βₜv

for a binary basis of F, chosen separately for each label. Use N = tn.
For any union of whole blocks the binary rank is t times the old
rank, since its binary span is precisely the old F-span viewed over
the smaller field.

In the hidden order replace each label by its whole block in public
internal order. Greedy takes all t columns or none according as it
took the original label or skipped it. The rank increment over a
block is t or zero, and each increment inside it is zero or one.
The maximum prefix surplus 2r(P)−|P| scales by exactly t since it
is monotone within a block. Two complementary bases lift to two
complementary bases.

Comparisons inside a block are free to simulate. Comparisons across
blocks take one original comparison. Therefore a single prediction
or full recovery has exactly the same optimal cost under the lifted
prior as under the original. The reverse simulation compares one
representative per block. In particular this statement concerns
the **promised** orders. The new matroid also permits arbitrary
interleavings if we ask for worst-case optimisation.

Here are two ways of transferring batches.

* If the source proof gives conditional error at least ρ per label
  before an exceptional event of probability at most A E c, the same
  argument gives E[R − e/ρ] ≤ As E c for at most s binary reports.
  Each simulated report predicts a source bit. Repetitions cause no
  problem by linearity of expectation. Here R,e,c count reports,
  mistakes and comparisons respectively.
* Exactly s binary reports at expected error fraction η yield
  l = max(1,floor(s/t)) distinct original reports at the same or
  better expected error fraction. For s < t pick a uniform report.
  Otherwise arrange reports consecutively by source label on a
  circle of s positions. Take l positions t apart starting at a
  uniform position. The wraparound gap is at least t, so no source
  label occurs twice. Conversely ceil(s/t) original reports suffice
  by replication and uniform thinning.

## Why one block needs care

Assume M has two complementary bases B and D and 2r(S) > |S| for
every proper nonempty S. Identical scalar bases can destroy strictness.
For instance expanding two identical nonzero columns gives t disjoint
parallel pairs. For **t ≥ 3** we can always enforce strictness.

Represent in B coordinates. Pick a nonzero entry in row b and column
y of the D matrix. Use an arbitrary binary basis on b. Choose the
basis of y so that the binary projection from y onto the b block
is the following invertible t by t matrix T, with indices from zero.

* Column j has ones at j and j+1 modulo t.
* Add a further one at row 2 in column 0.

This is possible since multiplication by the chosen entry is invertible.
If Tz = 0 then summing rows gives z₀ = 0. The other equations now
give equality of all cyclically consecutive coordinates. Thus z = 0.
Every proper nonempty collection of columns touches strictly more
rows than its size, by the diagonal and cyclic successor.

Suppose a binary subset X is tight, with rank |X|/2. The two expanded
bases each contribute exactly |X|/2 columns to X, and either
contribution spans X. Write aₓ for the number selected in block x.
For **each** nonzero entry (i,j) of the D matrix, projection onto
row block i maps the selected columns of j into the selected
coordinate subspace of i. The projection is invertible on the full
block, so aᵢ ≥ aⱼ.

For 0 ≤ h < t consider S = {x : aₓ > h}. Every D column of S is
supported on B rows of S, so r(S) = |B ∩ S|. Consequently

    |B ∩ S| ≥ |D ∩ S|,

strictly for proper nonempty S. Summing over h gives equality since
the two contributions to X have equal size. Thus every S is empty
or full, so all counts have a common value a. For 0 < a < t the
selected a columns at y would touch at most a rows at b. This
contradicts the property of T. This proves strict balance.

## Applying the transfer

1. In [scrambled symbols](FIELD_REPORTS.md#any-fixed-advantage-and-the-flat-game)
   take q = 2^t and fixed odd dimension m large enough for δ and d.
   Before collision success is at most 1/2+δ/2 for either prediction.
   The horizon is Θ(√q), which is Θ((N/log N)^(1/(2m))) since
   N = t q^m. The concentration proof there makes the original
   prefix surplus at most n/(4d). After expansion it is at most
   N/(4d). Mix in weight 1/q uniformly over **binary label orders**
   of surplus at most N/d, including interleavings. This changes
   success by at most 1/q and costs on the original component are
   still charged with weight 1−1/q. The
   [support argument](../prediction/FLAT_GAME.md#restoring-the-support-conditions)
   thus gives the remaining promises. For the penalty-128 game
   enlarge m to give conditional error at least 1/4. A deterministic
   tree asking any question pays at least one comparison, absorbing
   the extra s/q into O(s E c/√q). A tree asking nothing has
   nonpositive score by the original fair marginals. Average over
   coins last. Hence no cap o(√q) suffices at a fixed positive price.
2. With m = 3 on the unmixed prior, [field batches](FIELD_BATCH.md)
   and the circle argument give the following bounds for s mandatory
   binary predictions at 90% expected accuracy:

       Ω(√q + √(s/(tq)))  to  O(√(q log q) + √(s/(tq))).

   Already Θ(N) simultaneous guesses for a small enough constant
   fraction can all be correct with probability at least 0.999 in
   O(√(q log q)) comparisons. Exact promised recovery takes
   Θ(q log q) comparisons.
3. With [scrambled cosets](HIDDEN_FIBRES.md#growing-fields) in fixed
   dimension 2k+1 we get Ω((N/log N)^(k/(4k+2))) at error at most
   1/(2^(k+2)(k+1)!). Choose k so the exponent strictly exceeds
   1/4−ε to absorb the logarithm.

## Checks and limitations

[Lean](../../LinearMatroid/ScalarBlocks.lean) proves the within-block
rank formula from the endpoint ranks and unit increments, the prefix
bound, the layer sum and equality argument, and the cyclic closure
step. The vector-space construction, simulation and prior arguments
are written proofs. [Small checks](../../scripts/check_scalar_blocks.py)
enumerate every subset and all block orders for two lifts of U(2,4)
over GF(8), and check the obstruction and its fix for U(1,2).

Replicating labels multiplies the size by t. In particular a linear
binary comparison algorithm would give an O(n log q) bound by this
simulation, linear for fixed q. The lower bounds on a first guess
do not imply a superlinear cost for solving the whole matroid.
