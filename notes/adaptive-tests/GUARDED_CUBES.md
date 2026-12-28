# Even set extrema need adaptive rounds to expose short proofs

[Decoding the splits](CUBE_DECODE.md) gives matching linear-budget round
bounds on these hard distributions, even with adversarial moves.

[A final hidden split](ATOM_WINDOWS.md) also limits what can be
learned with free access to all comparisons touching a sample.

**Update.** [Unordered selections](../lower-bounds/SELECTION_BARRIER.md) obey the
same round lower bounds when charged by total requested quota.

Can we choose a linear dictionary of sets using only the unweighted
matroid, learn their minima, and then expect many winners to have
short certificates? **No, even if we include maxima and give the
dictionary a bounded number of adaptive rounds.**

A query returns the identity of the cheapest or dearest label in any
specified nonempty set, at unit cost. The transcript includes the
inequalities from that extremum to every other member. Each batch
can use all prior answers and private coins. Internal comparisons
used to implement a query are unavailable. Ordinary comparisons
are special cases.

**Theorem.** Fix k ≥ 0, δ > 0 and R ≥ 1. On binary matroids given
as two disjoint bases, with n = 2^(d+1), each of the following tasks
requires Ω_{k,δ,R}(n log⁽ᴿ⁾ n) worst-input expected queries in R rounds.

* Expose in expectation at least δn labels whose actual membership
  has a certificate of at most k additional true pair comparisons.
  Count both winners and losers. No need to find or exhibit a single
  certificate. Certification is against **all** orders consistent
  with the transcript and those comparisons.
* Predict a rank-sized set missing at most (1/8−δ)n winners in
  expectation. Here the certificate parameter is irrelevant.

The two claims use different distributions. With a linear query budget
both tasks need Ω(log* n) rounds even in worst-input expectation.
This strengthens the [comparison batch barrier](../lower-bounds/BATCH_BARRIER.md)
in both the query type and the preparation objective. It leaves open
unrestricted adaptive linear optimisation. A comparison implementation
of one batch of extrema might acquire useful information beyond the
reports themselves.

## Hide the subcubes behind whole pairs

Use the Boolean cube from the comparison barrier. At each subset S
of [d] put a pair with binary columns

    a_S = e_S,       b_S = ∑_{U ⊆ S} e_U.

Both families are bases. Fix d = d₀ > d₁ > … > d_R = t ≥ 1.
In each dimension-dᵢ parent choose dᵢ₊₁ of its free coordinates
uniformly, independently at every node. Its children fix the others
and are ordered lexicographically by those fixed bits, zero first.
Generate this full tree even for pairs subsequently moved. The
**reference** order visits terminal cubes in tree order. For the
certificate task visit their pairs lexicographically, a before b.
For prediction use the terminal rule below. In both cases every
within-pair comparison has the same result.

Modify each parent just before descending into its children. Each
pair still present independently becomes an early guard with probability
ηᵢ, a late guard with probability ηᵢ, or neither, where 0 < ηᵢ ≤ 1/2.
Place early guards first, then recursively ordered children omitting
all guards, then late guards. Keep each guard pair together in fixed
internal order, ordering guards within a group by a fixed label rule.
Removing all guard labels leaves the same subsequence in both orders.
For the guard label set H,

    E |H| ≤ 2n ∑ᵢ ηᵢ.

### Why even a huge set query has a small chance

After each batch expose the splits, guards and block order at that
level. A child hit internally is discarded and its entire interior
revealed. A surviving parent is a contiguous block of remaining pairs
with no previous query result depending on their internal order except
for within-pair comparisons. Conditional on these exposures, all
splits and guard choices still to be made inside surviving parents
have their original laws. The history determines the next batch
after fixing its coins. The exposures are for the proof only.

For a minimum query only the first already exposed block containing
a queried label matters. If this is a surviving parent, let m count
the distinct queried pairs there. An early guard among them settles
the query without hitting a child. Otherwise consider the first
nonempty child for this query, if any. Only if it contains at least
two distinct queried pairs do we discard it. All other answers are
determined by the exposed information. A maximum works from the
other end. In particular each query discards at most one child.
For a whole batch take the union of these discards before revealing
any discarded interiors.

Two distinct pairs fall in the same child with probability at most
dᵢ₊₁/dᵢ, since any one differing coordinate must stay free.
The split and guard choices are independent. The probability of a
discard by the query is therefore at most

    (1−ηᵢ)^m binom(m,2) dᵢ₊₁/dᵢ ≤ ηᵢ⁻² dᵢ₊₁/dᵢ.

For m ≥ 2 multiply the binomial factor by ηᵢ² and compare with
the probability of exactly two early guards. This is the reason to
move a few pairs. A union bound alone would depend on the size of
the requested set.

With Qᵢ queries in batch i+1, the expected number Z of labels in
all discarded subtrees, counting their full reference sizes, satisfies

    E Z ≤ ∑ᵢ 2^(dᵢ₊₁+1) ηᵢ⁻² (dᵢ₊₁/dᵢ) E Qᵢ.               (1)

## What moving guards does to the matroid

A terminal cube containing no guard is contiguous in both orders.
For **all but at most 2|H|** such cubes the entire slice rank
function is unchanged. A slice contracts all earlier labels and
restricts to the cube. This statement works for any matroid and
any two orders agreeing off H, with the indicated contiguity.

Indeed partition the common subsequence into terminal cubes with
guard labels removed. Compare their rank increments in that
subsequence to the total greedy wins of their remaining labels in
one full order. Each block can only lose wins by inserting guards,
by diminishing returns at each retained label. The sum of losses
is at most |H| since total rank cannot decrease and each guard wins
at most once. Repeat for the other order. For an intact block
without a loss the full block rank increment agrees with the common
one in both cases. This implies agreement for every subset A of
the block B. The drop on A from adding earlier guards is nonnegative
and at most the drop on B, by applying diminishing returns to B−A
after A. No union bound over internal permutations is needed.

Thus outside at most

    Z + 3 · 2^(t+1) |H|                                        (2)

labels, final blocks are intact, unhit and have the reference
slice. The factor three pays once for blocks containing guards
and twice for rank losses. All these exceptions can be determined
without revealing the internal orders of the surviving intact blocks.
For blocks containing guards, count the remaining greedy wins by
rank differences between the ends of the contiguous remainder.
Equivalently test the slice rank functions only at intact blocks.

## Many comparisons are needed even with perfect advice

Earlier complete blocks in the reference order form a downset of
indices, hence span exactly their unit coordinates. Modulo that
space, the slice on a terminal cube is the same Boolean construction
on its t free bits. Indeed all subsets outside the cube of a cube
index occur earlier. Use the free-bit indices below.

On the certificate distribution all a labels win and all b labels
lose within a good block. Any rearrangement there preserving a before
b within each pair preserves all reports. We give disjoint ways of
changing each answer.

* For a_S and each i outside S, move the pairs indexed by subsets
  of S+i containing i that currently come after a_S to immediately
  before it. All units on subsets of S+i except S now precede a_S,
  as does b_{S+i}. They span e_S. Different i use disjoint families.
  Any violated additional comparison must have its **dearer**
  endpoint in the moved family.
* For b_S and each i in S, move the earlier pairs indexed by
  supersets of S−i missing i to immediately after b_S. No preceding
  column now has a one at coordinate S−i, whereas b_S does.
  In particular a_S does not supply that coordinate. Different i
  use disjoint families. A violated additional comparison must have
  its **cheaper** endpoint in the moved family.

Preserve internal order in each move. One comparison can rule out
at most one of the indicated moves for a given label. Thus the
required lengths are at least t−|S| and |S| respectively. At most
a fraction

    p(t,k) = 2^(−t) ∑_{j=0}^k binom(t,j)

of a good block has a short certificate. This concerns actual
certificates, even if a different short proof could be chosen for
every label and every completion.

## Prediction

Take t = 1. At each intact terminal block S ⊂ T use a fresh fair
choice between

    a_T, a_S, b_T, b_S      and      a_T, b_T, a_S, b_S.

For a block with guards just omit the removed pairs from this rule.
In a good block the slice has a_T = e_T, a_S = b_S = e_S and
b_T = e_S + e_T. The winner other than a_T is equally likely to
be a_S or b_T. The hidden bit remains fair conditional on the
exposures. Every prediction therefore has expected symmetric
difference at least one per good block. For a rank-sized answer,
expected misses are at least

    (n − E Z − 12 E |H|)/8.

## Choosing the scales

For certification choose constant t so p(t,k) < δ/3. For either
task take ∑ ηᵢ sufficiently small depending on t and δ so the
expected guard term in (2) is below δn/3. Thus E Z = Ω(δn).
For fixed R use equal ηᵢ and dᵢ₊₁ = floor((log₂ dᵢ)/2) except
for the final split to t. The earlier coefficients in (1) are
O_R(log dᵢ / √dᵢ) = O_R(1/dᵢ₊₁), and the last is O_{R,t,δ}(1/d_{R−1}).
This proves the fixed-round bound.

For a linear expected budget Cn, keep the same intermediate rule
until the last dimension still at least a large constant T, then
split directly to t. Give the final split guard probability η,
the preceding one η/2, then η/4, and so on back to the root.
Take η a sufficiently small fixed reciprocal integer. The last
coefficient is O_{η,t}(1/T). At j ≥ 1 steps back from the final
split the coefficient is O_η(4^j / dᵢ₊₁). Consecutive intermediate
dimensions going backwards grow by at least a factor eight for
T sufficiently large, so dᵢ₊₁ ≥ 8^(j−1) T. All coefficients
are O_{η,t}(1/T). Choosing T sufficiently large contradicts the
required E Z. This schedule has log* n − O_T(1) splits by the
[iterated-log calculation](../lower-bounds/BATCH_BARRIER.md#how-many-rounds-with-linear-work).
Algorithms with fewer batches can pad with empty ones. For expected
rounds truncate at a constant multiple of the worst expected count,
losing at most δ/2 in the target fraction by Markov's inequality
and using any rank-sized prediction on timeout. This gives Ω(log* n).

## Checks

[GuardedCubes.lean](../../LinearMatroid/GuardedCubes.lean) verifies the
rank implication for every subset, the two deficit counts, the
disjoint relocation charge and the two-success counting bound for
reciprocal integer probabilities. The distributions, exposure
induction, cube moves and asymptotic choices are written proofs.
