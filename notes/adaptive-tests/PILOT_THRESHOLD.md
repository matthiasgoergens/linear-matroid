# One comparison to read a large sampled count

[When scaling leaves ranks unchanged](PILOT_RIGIDITY.md), every majority test with q ≥ 3 rejects every label. Some binary matroids force this for all exact block presentations even with linear-size blocks, in both orientations.

[Redistributing sampled demand](FACE_REPAIR.md) extends the capacity bound to bounded private blocks. For example, the repeated union can include a private matroid on every block.

[Counting capacity increases](PILOT_BREADTH.md) gives expected linear comparisons for the union of k copies of any matroid when k ≥ L^(1+η) for any fixed η > 0, with L = ⌈(1+log* n) log₂(2+2 log* n)⌉.

How many hidden groups of competitors can we afford? In the
[coordinate example](../ideals/COORDINATE_OWNERS.md) the right groups
can be inferred from a few specially placed prices. Here is an
algorithm that handles **all orders** on those matroids and permits
arbitrary eligibility lists. It never tries to identify the groups.

Take n priced labels, each eligible for any subset of h resource
types with arbitrary integer capacities. Select a maximum number
of labels assignable to slots, minimising the cost of the selected
set. Write H = 1 + log* n, L = ⌈H log₂(2H)⌉ and
P = L ⌈log₂(2L)⌉. Only weight comparisons cost anything. Use public
tie breaking.

**Theorem (written proof).** For every integer d ≥ 8 the exact
expected comparison cost on every input is

    O(n + h P d⁴ · 4^⌈log_{d/4} L⌉).                          (1)

In particular this is O(n + h L 2^O(√log₂(2L))) by choosing
d = 4 · 2^⌈√log₂(2L)⌉. Thus h ≤ n/L^(1+η) for **any** fixed
η > 0 suffices for expected linear comparisons. This improves
the dependence on h in [capacity scaling](SCALED_PILOT.md).
The number of eligible pairs is unrestricted. Structural work
can be exponential.

More generally (1) holds for the [block model](BLOCK_PILOT.md)
with bounded block size b, constants depending on b, and for
every minor with the same h. The rank is

    r(X) = min_z g(z) + Σ_B F_B(X ∩ B,z)

where z ranges over subsets of h hidden bits, g is integer
submodular with minimum zero, and F_B is jointly integer submodular,
zero at empty visible input for every z, with visible increments
in {0,1}. For matching, g sums capacities and each singleton term
counts its label if present and at least one eligible type is
outside z. The formula follows by the bipartite min cut. We can
use any normalised monotone integer submodular g on types instead.

A universal construction with h ≤ n/L^(1+η) would suffice.
This particular exact representation strategy has an [obstruction](ATOM_BARRIER.md). For bounded blocks
the visible support norm below is O_b(√(hn)), whereas on the binary
examples even the visible witness charges alone force linear mass.
The method still allows different surrogate presentations at each
recursive call if their greedy answers have sufficiently few errors.

## 1. A threshold primitive independent of the presentation

Suppose a matroid on occurrences has a solved sample with greedy
basis J on u distinct sampled keys (some keys can have no winners).
For each of v external labels x, test whether a designated occurrence
e wins over the cheaper sampled occurrences together with an arbitrary
known extra set W of at most bq−1 occurrences, excluding e. Extra
sets need not agree across queries. Assume sampled keys are distinct
from the external keys and W is outside the sample.

We can answer all these questions in expected

    O(v + u log₂(2 + v(bq)²/u))                               (2)

comparisons. The second term is zero at u = 0. The same formula
works when the sample is a restriction of a different extension
for each test, provided its solved restriction is common.

For analysis remove sampled winners from J in decreasing key order,
whole keys at a time. With J' the remaining winners, track

    a = rank(J' ∪ W) − |J'|,
    c = rank(J' ∪ W ∪ {e}) − |J'|.

Both functions of the removed key set are monotone submodular.
Submodularity follows by complementing the key set, using disjoint
key classes and subtracting a modular function. Removing winners
reduces rank by at most their number. The values are between zero
and bq by independence. The bit c−a is nondecreasing along removal
by diminishing returns. **It can switch only at a positive jump of
c**, since a cannot decrease.

Use [batched jump lists](../batches/SPAN_BATCH.md#a-tool-for-small-budgets)
on c minus its initial value for every query. This costs the second
term of (2). A key skipped on the list had zero marginal and still
does when the prefix contains just its earlier jumps. Indeed the
full and shortened prefixes have equal value, hence so do their
extensions by that key by monotonicity and diminishing returns.
The bit agrees on those two prefixes as well, since a is monotone
and c−a is monotone. Evaluate both ranks at all listed prefixes for
free. Thus we know the first key at which the bit becomes one,
or that it is constant. In the former case compare x with this
key once. The bit is one exactly when the key is dearer than x.
At that stopping prefix of removals, the remaining J' spans the
cheaper part of the sample. This proves the claim. The algorithm
does not sort the sample or find x's slot on the list.

## 2. Sample whole blocks once

In a call on v live labels, make an augmented presentation of at
most bv labels for the minor. In every original block still meeting
the live set put back its contracted labels as public dummies ordered
before all live labels. Drop deleted labels. Absorb terms of blocks
with no live labels at their contracted input into g. Subtract the
new minimum of g. The resulting rank at all dummies plus any live
set equals the original rank there including all contractions, up
to a constant. Contracting the dummies gives precisely the desired
minor. The dummies need not be independent. This construction always
starts from the original presentation.

For an integer q ≥ 1 retain each augmented block independently with
probability 1/q. On retained labels solve greedy for the function

    R(X) = min_z g(z) + q Σ_B F_B(X ∩ B,z).

An absent block contributes zero. The function is monotone integer
submodular with increments at most q. Use the [symmetric occurrence
matroid](../repair/COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies)
on q copies per label. With u retained labels the exact solve costs
O(uP) expected comparisons for q ≤ P, by [hybrid passes](../repair/HYBRID_PASSES.md)
with zero forecasts and error at most qu. Its mean cost is O_b(vP/q).

Write G for the augmented true greedy basis. The [block sampling
inequality](BLOCK_PILOT.md#2-sample-blocks-and-inflate-their-contributions)
bounds the expected sum over sampled labels of absolute differences
between their counts and q times their G bits by

    √((q−1) h Σ_B |B|²) ≤ b √((q−1) h v).                    (3)

For clarity, g need not be monotone after contraction. Pin the bits
in the greatest minimiser at empty and those outside the greatest
minimiser at full, since every original prefix has a minimiser in
this interval. Use this pinned presentation for the sample too.
The joint support (1_G,0) then has full equality and decomposes
over the terms as in [atom sampling](ATOM_PILOT.md#the-sample-lemma).
The visible term's hidden coefficients are nonpositive by the empty
input test and have total magnitude at most |B| by full equality
for that term. Only those terms are randomly scaled. The resulting
modular imbalance has variance at bit j equal to q−1 times the sum
of squares of their coefficients at j. The projected variation
bound and Cauchy–Schwarz give (3).

For each live label force its own block into the sample and predict
membership by whether the augmented count is at least ⌈q/2⌉.
For retained blocks use their solved counts. For an absent block,
sort its boundedly many labels. Apply (2) with e the ⌈q/2⌉th copy
and W all copies of cheaper blockmates plus earlier copies of x.
The bit for e gives precisely the prediction by symmetry. Since
E u ≤ bv/q, concavity of the logarithmic perspective bounds (2)
in expectation by O_b(v + (v/q) log₂(2+q³)) = O_b(v).

Each forced count ignores its own block coin, and agrees with the
sampled count when retained. Thus forcing multiplies the expected
error sum by q. Each wrong bit costs at least q/2 count error.
The expected number of wrong live bits is at most

    2b √((q−1) h v).                                          (4)

## 3. Adjust density on the successive minors

If h = 0 the blocks are independent and we sort them separately.
Otherwise take

    q = min(P, 1 + floor(v / (4 b² h d⁴))).

By (4) the expected bit error is at most v/d². The cost including
the exact pilot is O_b(v + h P d⁴). Use a [repair square](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
on the actual live minor with both rates 1/d. Its expected total
child size is at most

    2v/d + (2d−2)v/d² ≤ 4v/d.

The other costs of a square are expected linear in v. Every child
is another minor of the original matroid. Stop at depth
⌈log_{d/4} L⌉ and solve exactly at the [general rate](../general/FUTURE_TREES.md)
of O(L) per label in expectation. The frontier costs O(n) by the
size bound. Earlier expected volumes sum geometrically, and there
are at most four children per node. This gives (1).

## 4. What would suffice on arbitrary matroids?

On every current problem of v labels let P be evaluated at v.
Allow expected O(v) comparisons to choose a surrogate block
presentation, possibly wrong, before sampling. Use q = P.
For the support vectors of its visible terms put

    W = Σ_j √(Σ_B u_Bj²).

Here −u_Bj is the hidden coefficient of term B at bit j. These are
the coefficients in the proof of (3), chosen before the sample.
The proof gives expected Hamming error at most

    E[distance to the surrogate greedy mask + 2√(P−1) W].

It suffices to make this ≤ 0.174v, by [ticket replay](../repair/TICKET_REPLAY.md).
For example, 0.1v expected wrong surrogate bits and h ≤ 0.001v/(bP)
suffice, since W² ≤ h Σ |B|² ≤ hbv without dummies. Each recursive
instance may use a new presentation. A small h can be replaced by
a bound on W alone. The solver never needs the support vectors.
The obstacle is constructing the surrogate cheaply.

[Lean](../../LinearMatroid/PilotThreshold.lean) checks persistence of
the bit, recovery at equal larger-table values, the first jump rule,
majority rounding and the squared error calculation. The support,
batch algorithm, expectation and recursive cost are written proofs.
The [threshold checker](../../scripts/check_pilot_threshold.py) compares
the shortened jump computation to direct forced-block ranks on
small random examples with hidden coverage costs and private caps.
