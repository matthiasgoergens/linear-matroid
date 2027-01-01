# Linear comparisons require at least doubly logarithmic rounds

[Wrapping the lattice](TORUS_REPORTS.md) hides every boundary label and gives an adaptive lower bound for reporting one winner.

[Two candidate partners per label](../prediction/PIVOT_CHAINS.md) give a deterministic one-round prediction when nearly all labels belong to hidden adjacent pivotal pairs.

[Adaptive scans and rank partitions](SCAN_ROUNDS.md) can require Ω(n log⁽ᴿ⁾ n) charge in R rounds, even when one extra round of ordinary comparisons suffices at linear cost on the promise.

[Equal-norm directions](SHELL_ROUNDS.md) give nearly n bits of residual uncertainty and one extra round decoding at cost n+o(n).

[Grouped leaves](PREFIX_ROUNDS.md) extend the round lower bound to a menu of bases and hidden prefix choices.

[Recursive translations](TRANSLATION_LIFT.md) give a stronger fixed-round exponent for exact optimisation and sufficiently small error, even for multiset selection queries.

A binary matroid can hide a large number of independent two-element
choices. A useful comparison has to hit the right pair. We hide these
pairs recursively, using a matrix with many different decompositions
into smaller copies of the same problem.

**Round lower bound.** Give the algorithm the entire unweighted
matroid, even as a binary matrix consisting of two disjoint bases.
It may ask any batch of weight comparisons in a round, using all
earlier replies and private randomness. Fix any δ < 1/2. Require on
every strict order an arbitrary mask with expected Hamming distance
at most δn from the minimum basis. Then

* For each fixed R ≥ 1, worst-input expected work in R rounds is at least

      n^(1 + 1/(2·3^(R−1)−1) − o(1)).

  In particular the one-round bound is n^(2−o(1)), the two-round
  bound n^(6/5−o(1)), and the three-round bound n^(18/17−o(1)).
* O(n) worst-input expected work requires Ω(log log n) rounds,
  even if the round budget is also in worst-input expectation.

These hold for all sufficiently large even n. Hamming distance counts
both missed winners and extra labels. For rank-sized predictions
divide the stated error allowance by two to count exchanges.
Exact optimisation is a special case. This strengthens the prediction
bound from [hidden subcubes](BATCH_BARRIER.md) for pair comparisons.
It does not give a superlinear work lower bound with unrestricted
adaptivity. A separate consequence below rules out one universal
[rank-based skipping rule](../prediction/PARALLEL_SLOTS.md).

## Reading a matrix in blocks

Use the representation [I | A]. Call the identity elements rows and
the elements of A columns. Both sides have the same size. A is upper
triangular with diagonal ones in a public indexing.

Suppose some row and column groups have been paired into blocks. Put
all unused rows first, visit the blocks in a specified order, then
put all unused columns last. Within a block allow arbitrary interleaving.
Suppose each column of a block has support only on its own rows,
earlier blocks' rows and unused rows. Then inside that block greedy
runs on [I | the diagonal block of A]. Indeed at entry the processed
span is precisely the coordinate space of the earlier rows, including
unused ones. At exit the block's identity elements have added all
its own coordinates. This proves the assertion inductively, regardless
of which elements won. All unused columns lose.

## One round by translation

Choose p different directions v in {1,…,q}^d, with q^d ≥ p.
Put C = 1+dq². Use a box of integer points (x,z) with d horizontal
coordinates of width W and one height of width H, starting at zero.
For each point put a one on the diagonal of A. For each v also put
ones from every row to the column translated by

    s(v) = (v, C−‖v‖²)

whenever the destination stays in the box. These are forward shifts,
so the matrix is triangular. All diagonal and shifted entries are
distinct. The score lᵥ(x,z) = 2v·x+z satisfies

    lᵥ(s(u)) = C+‖v‖²−‖u−v‖².

Thus the shift v uniquely maximises the score increment, also
beating the diagonal. For the chosen v form a block of each row
and its translated column. Visit blocks in **decreasing row score**,
breaking ties publicly. Every other supporting row of the column
has strictly larger score, so the block test applies. Each diagonal
block is [1]. Its two labels are consecutive and the cheaper wins.
Every combination of the swaps is possible. The all-row-first
choice within pairs has the same optimum I for every v.

Choose W ≥ dhq, H ≥ hC. At least a fraction 1−2/h of rows are
paired for every v by the union bound on boundary strips. For fixed
h and large p take d = ceil(√log₂ p), q = ceil(p^(1/d)), and
the indicated minimum integer widths. Then the box volume is

    W^d H = p^(1+o(1)),

since its log is log p + O(d log(dh) + (log p)/d + log h).
Under a uniform hidden direction, a comparison fixed in advance
hits a pair with probability at most 1/p. Flip independent fair coins
within pairs. No comparison outside a pair conveys anything about
its coin. This is the one-round construction.

## Hiding a child in a larger matrix

Let the child matrix A₀ have b rows and b columns. We want p possible
splits of a parent, each putting almost all labels in blocks with
diagonal matrix A₀. Crucially, **any two distinct labels share a
block in at most one split**, even if they are on the same side.
Translating identical copies without mixing their rows would fail.

Here is a lift for the fixed-round exponent. Use the box above, now
replacing each point on each side by labels (i,a), with i from 0 to
b−1 and a in a field of size P, a power of two between max(p,b)
and twice that number. Identify indices i with distinct field elements
and give each v a distinct field element tᵥ. This field only indexes
labels. The matrix itself remains binary.

Include the identity in the parent. For each v and valid translated
point pair, and for every field element c, place a copy of A₀ between

    rows at the source with labels (i,c+tᵥ i),
    columns at the destination with labels (j,c+tᵥ j).

For fixed v these blocks are disjoint, covering the same fraction as
before. The score calculation excludes all other directions inside
a block or between blocks in the wrong order. Equal-score sources
from the same direction have disjoint groups. A cross-side pair
determines v by the translation. Two distinct labels of one side
in a block have different indices, so their field differences determine
the slope and hence v. The parent side size is bP times the box volume.

## A two-dimensional lift with explicit constants

For the growing-round theorem it is convenient to avoid variable
dimension. The following alternative works on integers. Index parent
coordinates by (y,z) in a box of widths

    B = 4b,     W = Bph,     H = 3Bp²h.

Here h is a positive integer. Include the diagonal and use child
indices i,j starting at zero. For each slope t in {1,…,p}, lift each
one A₀[i,j] from every row with y mod b = i by the shift

    (Bt + d, B(2p²−t²) − 2td),     d = j−i,

when the destination is in the box. The first coordinate increases.
Shifts from distinct slopes have disjoint horizontal ranges.

For a fixed t group rows (bk+i, z₀−2ti) with columns translated from
that same list by (Bt, B(2p²−t²)). Use all groups with

    0 ≤ bk < W−Bt,     2t(b−1) ≤ z₀ < H−B(2p²−t²).

The groups are disjoint. The horizontal fraction lost is at most
1/h and the vertical fraction lost is at most 1/h. A same-side
difference determines t by its slope −2t. Cross-side differences
determine t by their horizontal range.

Use score 2ty+z, constant on each row group. The t-shift scores
B(2p²+t²). A shift for u ≠ t falls short of this by

    (t−u)(B(t−u)−2d) > 0,

since |d| < b. The diagonal falls short too. For the same t the
residue fixes the child index and the shift stays in its own group
when the destination is a used column. Thus decreasing row score
again isolates exact copies of A₀. This lift has side size 48h²b²p³.

## Why previous rounds cannot reveal the next split

Start with the matrix [1] at height zero. At height j use the child
of height j−1, set p = bL with the same integer L throughout, and
take hⱼ = K(j+1)² with K a sufficiently large integer. At each
occurrence of a parent choose its own split uniformly and independently.
Use the block order above and recurse inside every block. Use independent
fair coins at the bottom. This defines an input distribution before
any queries. The matrix contains **all** splits and is public.

Start with the root clean. At round one expose its split after fixing
the batch. Discard unused labels and each child hit internally by a
comparison. Expose the entire interiors of discarded children. At
each further round repeat this inside every clean parent. The algorithm
can even receive these exposures at the end of each round.

Inductively all prior answers are determined by the exposure. A clean
parent has been contiguous and no earlier comparison has both ends
in it. Thus its internal random choices are still fresh conditional
on the history and next batch. Each query inside it hits a child
with conditional probability at most 1/p, costing at most 2b labels.
There is no extra factor for the number of parents. A query belongs
to at most one, and the expected charge is at most 2/L per query
over the entire algorithm.

After R rounds each clean leaf has two labels with a still independent
fair coin. Whatever mask is returned, each such pair contributes one
expected error. With Q total comparisons and ε = Σⱼ 2/hⱼ, this gives

    2 E errors ≥ (1−ε)n − 2 E Q / L.                         (1)

Take ε smaller than 1−2δ. This proves Ω(nL) expected comparisons,
including for randomised algorithms by conditioning on private coins.
It is enough to satisfy the input guarantee in expectation over this
distribution. Independent direct sums in a fixed public order obey
the same argument. Padding with a fraction ρ of unused labels adds
at most ρ to ε.

The two-dimensional lift gives side sizes b₀ = 1 and

    bⱼ = 48 hⱼ² bⱼ₋₁⁵ L³.

Consequently log bᵣ ≤ C_K 5^R log(2L), since the series of
5^(−j) log(48hⱼ²) converges. For a proposed expected linear budget
Cn choose a sufficiently large **constant** L so (1) contradicts it.
At R = floor((log₅ log n)/2) the root has size o(n). Repeat independent
copies to fill n, padding the remainder by parallel pairs. This rules
out that many rounds. For an expected round bound truncate after this
many rounds and output any mask on timeout. If the expected number
of rounds is less than a sufficiently small constant times the cutoff,
Markov's inequality increases δ by less than half the slack to 1/2.
Apply the same argument with that larger δ.

For fixed R use the translation construction for height one, then
the field lift. With L growing, bⱼ = L^(eⱼ+o(1)) where

    e₁ = 1,     eⱼ = 3eⱼ₋₁ + 2,     eᵣ = 2·3^(R−1)−1.

Indeed the lift costs b p^(2+o(1)). For every fixed small η > 0 take
L = floor(n^(1/eᵣ−η)), giving bᵣ = o(n). Repeat and pad as before.
Letting η be arbitrarily small gives the asserted exponent.

The same method applies to getting a fixed positive fraction of
labels down to bounded [possible-exchange degree](../exchanges/SWAP_COMPONENTS.md).
Use a constant-size upper triangular all-ones leaf of side s instead.
In each clean leaf every nonzero entry gives an edge by putting all
other identity labels in that leaf first and swapping the corresponding
two labels next. Thus at most 2k labels there have degree at most k.
Take k/s and the boundary loss sufficiently small. The first lift
now also uses the field, giving the weaker fixed-round exponent
1+1/(3^R−1)−o(1), still with the same growing-round obstruction.

## Decoding these orders with one extra round

For the exact prediction construction with a single pair at each
leaf, the hidden splits can be learned in one round per level.
Assume h ≥ 4. In the translation and field versions compare a row
at horizontal unit vector i and height zero against rows at horizontal
zero and heights 2s−1 for s = 1,…,q. Use any one public local label
at each point in the field version. These points are valid sources
for every translation. Scores 2vᵢ and 2s−1 are unequal, so the
replies determine vᵢ. In the integer lift use row bases at
(b,2pb) and (0,2pb+(2s−1)b) for s = 1,…,p. They are in the used
range for every slope and compare 2tb against (2s−1)b after removing
the common term. In each case only comparisons across children are
needed, so their interiors can be arbitrary.

After learning all splits, ask every actual leaf pair in one final
batch. In the integer lift the split cost per parent divided by
its size is at most 1/(96h²), summable over heights. For the fixed-R
construction the dq queries per parent are at most linear. Thus
R+1 rounds suffice with O(n) comparisons on these promised orders.
This includes the growing-round integer examples that force
Ω(log log n) rounds. It does not address general orders of the matrix.

## A limit on universal rank-based skipping

Suppose a public collection of matroid piles is fixed before learning
any prices. Each answer to a pair comparison adds its corresponding
element to a designated pile. A transcript is complete if every
unasked comparison has **at least one** possible answer already
spanned in its pile. Require a decoder achieving Hamming error at
most δn on every complete transcript and consistent order. This is
the coverage guarantee in [parallel slots](../prediction/PARALLEL_SLOTS.md).
We may use an arbitrary comparison subset by treating ignored questions
as loops. The decoder may see all the compared labels and outcomes.

Even for fixed δ < 1/2 this requires total rank n^(2−o(1)) in the
worst case. Use the one-round translation family. For every one of
A, take the comparison saying its identity row is cheaper than its
column. Call the resulting answer set F. All of F holds on the
all-row-first order **within blocks** of every direction. Choose a
spanning subfamily S of F in the piles of size at most their total
rank. This choice is independent of the direction.

For a given direction reveal the entire order except for the internal
comparisons of translated pairs whose forward answers are absent
from S. This complete transcript contains S, so every omitted question
is covered by its forward side. All omitted pair bits are free. If
there are u of them, two completions disagree on 2u memberships,
forcing u ≤ δn. Therefore S must hit at least

    (1−2/h)n/2 − δn

pairs per direction. Choose h large enough to make this linear.
The pairs are disjoint as comparisons across directions, giving the
claim since p = n^(1−o(1)). Even a decoder restricted to transcripts
produced by arbitrary sequential orders of live queries faces the
same issue. Process F first, asking only live questions on the common
forward answers. At most the total rank can be asked. Every skipped
question stays covered. For the chosen direction flip only unasked
internal pairs and then process all other questions identically.

This is a different condition from requiring that **all true cells**
be spanned as in the [single-span barrier](SPAN_BARRIER.md). The
argument does not rule out a particular scheduling algorithm whose
output works only on the transcripts it produces, or choosing new
piles adaptively after comparisons.

## Verification scope

[Lean](../../LinearMatroid/LatticeRounds.lean) checks the score gaps,
the two slope uniqueness calculations, the higher-dimensional support
inequality, the batch collision count given uniqueness, and the final
exposure inequality with denominators cleared. The matrix construction,
block reduction, field argument, deferred random choices and asymptotics
are written proofs.

[Python](../../scripts/check_lattice_rounds.py) constructs actual
binary matrices for the translation and both lifts.
It checks greedy outputs, projected columns and the disjointness of
internal comparisons across splits for both lifts.
