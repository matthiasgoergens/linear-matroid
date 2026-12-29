# Exact hidden prices can cost linear mass even when selection is enough

[When scaling leaves ranks unchanged](PILOT_RIGIDITY.md), every majority test with q ≥ 3 rejects every label. Some binary matroids force this for all exact block presentations even with linear-size blocks, in both orientations.

[Disjoint windows](ATOM_WINDOWS.md) extend the obstruction to
approximate representations when preparation has bounded rounds.

The [constraint sampler](ATOM_PILOT.md) needs a small quantity W
for a linear bound. Can a clever representation always obtain it?
**No, if the representation must give the actual rank on all sets.**

Draw a binary m by 2m matrix with independent fair entries. Write
n=2m. With probability tending to one the following hold together.

* For **every basis**, **every partition** into blocks of at most
  (log₂ m)/2 labels and **every** exact presentation and balanced
  support as in the sample lemma, W ≥ m − o(m). This also holds in
  the dual. It permits arbitrary numbers of hidden bits and terms,
  fractional supports, and choices made after learning the weights.
* Even the expected absolute imbalance Σ_j E|w_j| on independently
  sampling terms at rate p ≤ 1/2 is at least p(m − o(m)).
* Yet one deterministic linear selection misses only O(√m) winners
  on every order. Equivalently a surrogate of W ≤ √(2m) suffices
  up to O(√m) wrong bits. Exact optimisation follows by repair.

The first two assertions concern the *bound* on errors, not the
actual errors. They rule out the proposed universal small-W
preparation on the original rank. They leave open adapting the
rank to the comparisons or replacing it by a nearby one.

## What one exchange forces

Fix a basis G. For outsider y let N(y) be its exchangeable winners,
so C_y = N(y) + y is its fundamental circuit. Write b(x) for a
winner's block. Call y a witness for x when

    C_y ∩ b(x) = {x}.

A witness sees just that winner in the block and lies outside it.
Take a minimising hidden set z_y on the whole circuit. Its rank
is |N(y)|, exactly the number of winners present. Consequently
every term's lower support is tight, even if the circuit was
never a prefix of the true order. Here and below we use the
normalised presentation of the sample lemma and the global bounds
(1) there.

For block b write u_b for the negative of its support on hidden
bits. Each entry is nonnegative by testing the empty visible input
on a singleton hidden set. On local input A the slack

    F_b(A,z) − |A ∩ G| + u_b(z)

is nonnegative and submodular jointly. In particular the meet of
two zero-slack inputs has zero slack. The hidden price on z_y
in b(x) satisfies

    u_b(z_y) = 1.

Indeed removing x leaves an independent set of the same rank.
Reusing z_y cannot lower the total cost. By monotonicity this forces
F_b({x},z_y) = F_b(∅,z_y) = 0. Now use tightness.

Let J_x be the positive coordinates of u_b present in z_y. This
set is independent of the witness or the minimiser. For another
witness take the meet of the two tight inputs. It still has local
input {x}, and its cost is zero by submodularity of F_b and
nonnegativity of F_b (also at the join). Thus the intersection
still carries one unit, forcing precisely the same positive bits.
Equivalently, one may take the meet of the two zero-cost singleton
inputs for F_b alone and apply the lower support bound.

**Separation.** If y witnesses x and omits another witnessed winner
x' from N(y), then J_x and J_x' are disjoint. In the block of x'
intersect the tight input for its own witness with the tight input
for y. Their visible intersection is empty. Tightness now forces
zero price on the hidden intersection, so no positive bit of J_x'
can be present in z_y.

Thus on any set of witnessed winners where each pair can be
separated in at least one direction, the J_x are disjoint. Each
charges at least one unit to W, since the norm at a bit dominates
the absolute contribution from any one block. For the actual
imbalance, condition on all coins except that of this block.
For a coefficient of magnitude a the two possible sums differ by
a, so their mean absolute value is at least min(p,1−p)a. Sum over
the disjoint bits. No independence between different bits is used.

For singleton blocks this gives a sharper statement. Group
non-coloop winners by equality of their sets of exchangeable
outsiders. Distinct groups have disjoint bit sets by separation.
Within a group of size s the triangle inequality for Euclidean
norms gives at least √s, since each of the s different block terms
contributes one in total on its own bits. Hence

    W ≥ Σ_groups √s.

This explains the square roots in the capacity examples directly
from the matroid, without reference to a routing.

## A uniform bound over all bases and blocks

Put k=⌊(log₂ m)/2⌋, t=16·2^(k+1). Fix a set G of m columns and
condition on its being a basis. Express all other columns in that
basis. Their supports N(y) form an independent fair binary matrix.
For the complementary basis of the dual the matrix is transposed:
the representations [I A] and [Aᵀ I] have orthogonal row spaces.
Thus the same probability estimates work in both directions.

A bad pattern specifies at most k+1 winner rows, one marked, and
has at most k outsider columns with a one on the marked row and
zeros on the other specified rows. For fixed rows and mark its
probability is at most

    (k+1) m^k exp(−(m−k)/2^(k+1)) ≤ exp(−m / (2·2^(k+1)))

for large m, by choosing up to k exceptional columns. Badness
events on disjoint row sets are independent. There are at most
m^(k+3) ways to specify one pattern. So the chance of t disjoint
bad patterns is at most

    exp(t(k+3) ln m − 8m) = exp(−8m + o(m)).

This absorbs a union bound over both orientations and at most
4^m possible bases. Conditioning causes no loss: for each proposed
basis multiply its conditional failure probability by its probability
of being a basis. The original matrix has full row rank except with
probability ≤ 2^(−m) by testing nonzero row combinations.

For each basis take a maximal family of disjoint bad patterns.
Its union of rows has size at most (k+1)t. Discard blocks meeting
these rows, losing at most k(k+1)t = o(m) winners. For any remaining
winner x, specify its block's winner rows, marking x. More than k
columns realise that pattern, so at least one lies outside the
block. For any other remaining winner x', include its row as an
additional zero if needed. Again more than k columns work. This
gives precisely the witnesses and separations required above.
The argument even permits unbounded blocks with Σ_b |b|² = O(n):
first omit winners in blocks larger than k, losing O(n/k) more.

## The same inputs admit a cheap approximate presentation

For fixed m columns the probability of rank at most m−d is at most
2^(m−d²). Choose m−d columns spanning the others and test the d
remaining columns against that span. A union bound over 4^m choices
with d=⌈2√m⌉ proves that every m-set has rank at least m−d with
high probability. The cheapest m labels therefore contain at least
m−d winners. This also works in the dual by its rank formula.

The uniform surrogate has one hidden bit. Each singleton pays one
when present and the bit is off. Each of m hidden terms pays one
when it is on. Charge −1 at the bit to each winning singleton,
+1 to each hidden term and zero to the remaining labels. This gives
W=√(2m). Direct selection followed by [repair](../repair/SQUARE_REPAIR.md)
already takes expected O(n) comparisons. The contrast shows why
even a small change in the allowed rank can matter.

More generally, on each call allow a surrogate rank whose optimum
differs in expected ηn bits on the input, and a presentation with
expected W ≤ ρn for the **surrogate** optimum. The [one-sample
calculation](ATOM_PILOT.md#relevance-to-arbitrary-matroids) works
unchanged with total recursive fraction bounded by

    1/16 + 1/2 + 8(η + √15 ρ).

Use the surrogate for sampling and forcing, the original matroid
for repair. Any fixed bound below one suffices with expected linear
preparation and bounded block sizes. The random example satisfies
the structural bounds at the root. For general matroids this is
only a criterion.

[Lean](../../LinearMatroid/AtomBarrier.lean) proves the support intersection
and separation steps given the local slack properties and singleton
witness conditions, with denominators cleared. The matrix counting,
norm estimates and algorithmic consequences are written arguments.
