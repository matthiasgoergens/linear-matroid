# Why a useful batch can need log log n comparisons

[Scrambled field symbols](../lower-bounds/FIELD_REPORTS.md) extend the evaluation construction to growing fields and force polynomial cost for a reliable single report.

[Local laminar helpers](AFFINE_HELPERS.md) have a sharp gain bound on the affine prior. Pairs attain it, and pooling the answers escapes it.

[Parallel recovery](AFFINE_ROUNDS.md) takes Θ(m² + m 2^(m/r))
comparisons in r rounds, with an exact one-round cost of m(n−1).

[Approximate recovery](../certificates/AFFINE_ROWS.md) also requires Ω(m²) bits
for any fixed advantage over guessing. Even choosing a useful
family of nomination rows can cost this much.

**Update.** [Unreliable bucket advice](../entropy/BUCKET_ADVICE.md) also handles
orders close to the affine family with explicit omissions.

In the [posterior formulation](POSTERIOR.md), can we always make
progress by choosing a good comparison? What about an adaptive
experiment of bounded depth? **Both fail on binary matroids.**

Let m be odd, n = 2^m. There is a rank n/2 binary matroid partitioned
into two bases and a prior with every membership probability 1/2.
For a comparison transcript T the gain is

    E ∑ₓ (Pr[x wins | T] − 1/2)².

For this example, with logs to base two,

* Every comparison tree of maximum depth q ≤ m/6 has gain at most
  O(q 2^q / m), including adaptive trees with early stopping.
  Thus for each fixed ε > 0, every experiment of maximum depth at
  most (1−ε) log m has vanishing gain per expected comparison.
* A fixed batch of q ≤ m comparisons earns Θ(2^q / m). In particular
  q = ⌈log m + log log m⌉ gives a positive constant rate for large m.
* Exact recovery on the promised orders costs (1+o(1))m² comparisons,
  even allowing randomisation and measuring the lower bound in prior
  expectation. This is far below n.

So the depth needed for constant rate is (1+o(1)) log log n on
this family. The depth restriction matters. One can always toss a
rare coin to run a long experiment and keep the same gain per expected
comparison. This result limits a proposed proof of the general linear
bound. It gives no superlinear lower bound for optimisation.

## Labels, columns and orders

The labels are all m-bit vectors x. Put d = (m−1)/2. Give x the binary
column of evaluations at x of all square-free monomials of degree at
most d, including the constant. Use linear independence over F₂.
Choose a uniform invertible binary matrix U and an independent uniform
translation b. The cheap-to-expensive order is lexicographic on

    a(x) = Ux + b,

with zero before one. Only comparisons of these hidden keys are allowed.

**Greedy takes precisely the labels with at most d ones in a(x).**
Indeed affine substitution preserves the space of degree-at-most-d
Boolean polynomials by expansion and squaring a bit to itself. The
inverse substitution proves equality of spaces. We may therefore
reason in the transformed coordinates. A column wins exactly when
some such polynomial is one there and zero at all earlier points,
by separation from the span of earlier columns.

For a point with at most d ones use the product of its one coordinates.
Otherwise all proper subsets of its support occur earlier. On the
subcube of its support the XOR of all evaluations is zero, since
each monomial misses a varying coordinate. This rules out separation.
Exactly half the points win by complementation. Complementing every
coordinate is another affine map and gives the complementary basis.
The uniform translation gives the claimed marginals.

## One comparison reads one bit

Compare x with x+v for v nonzero. If j is the first one of Uv, the
comparison says exactly whether a(x) has bit zero at j. The algorithm
does not need to know j.

For fixed U, following a path of r queries simply pins at most r
coordinates of b, or is impossible. All other translation bits are
still fair and independent. Conditional on any one specified bit,
the absolute bias in winning probability is

    β = binom(m−1,d) / 2^m = Θ(1/√m).

The other bits matter to the difference precisely when they tie.
We use the elementary central binomial estimate throughout. For
example the central probability on 2l flips is the product of
1−1/(2i) for i=1,…,l. Taking natural logs gives −(ln l)/2 + O(1)
by summability of the quadratic remainders. The largest atom for
odd length is within a constant factor too.

For the batch, use the same direction v every time. Take anchors
0,e₂,…,e_q and v = e₁, with eᵢ the input coordinate vectors.
The answers specify one affine bit at all the anchors. Its value
flips along v. By affine extension they specify its value throughout
the 2^q points spanned by e₁,…,e_q. Even after averaging over U,
each of these points has bias exactly ±β, since its bit value is
known and all other translation bits remain fair. Outside that
span all conditional probabilities coincide by affine symmetry
fixing the queried points, and are 1/2 since the known bits inside
are balanced. The gain is exactly 2^q β². In particular every
single comparison has gain 2β² by affine symmetry.

## Upper bound for every short experiment

Fix a deterministic tree. Consider one positive-probability leaf of
depth r ≥ 1 and put h = 3r ≤ m/2. Call its event good if every
comparison on that path is resolved in the first h bits, and bad
otherwise. Revealing this extra flag can only increase gain by
conditional variance. We bound the two contributions to expected
gain *including* the probability of reaching the leaf.

### Good part

Reveal the first h output rows of the affine map, including the
translation bits there. Let Zₓ be the resulting conditional membership
probability minus 1/2. The unused translation bits are fair. For a
fixed x, revealing those h bits one at a time forms a martingale
whose increments have magnitude O(1/√m), since each step can only
matter at a single count of the remaining fair bits. Orthogonality
of the increments gives V = E Zₓ² = O(h/m).

The good leaf event A is measurable from the revealed rows. A
dimension-free estimate is crucial here. The Z vector sums to
zero and its law is invariant under affine permutations of the
input labels. Such permutations act transitively on distinct ordered
pairs by translating the first point to zero and mapping a nonzero
difference to any other. Thus the common off-diagonal second moment
is −V/(n−1). For every zero-sum vector w,

    E ⟨Z,w⟩² = n V ‖w‖²/(n−1).

Take w = E[Z | A], the shifts at this good leaf. Cauchy–Schwarz
applied to E[1_A ⟨Z,w⟩] = Pr(A) ‖w‖² gives

    Pr(A) ‖w‖² ≤ n V/(n−1) = O(r/m).

Empty events can be ignored. Conditioning on a rare transcript
therefore does not spoil the per-leaf bound.

### Bad part

For a fixed nonzero difference v the probability Uv starts with h
zeroes is (2^(m−h)−1)/(2^m−1) ≤ 2^(−h). All queries on the chosen
path are fixed. The unconditional probability of its bad leaf event
is at most r 2^(−h) by a union bound. No independence along the path
is needed. Omit self-comparisons throughout.

For fixed U, badness of this path depends only on U. Its answers pin
at most r translation bits. The same one-bit bound as above, now
summed in absolute value, bounds every conditional bias by O(r/√m).
Averaging over the remaining U preserves the bound.

The affine span of the endpoints has size u ≤ 2^(2r−1) ≤ n/2.
Every label outside it has the same conditional bias, because affine
permutations fixing the endpoints pointwise preserve the entire event
and act transitively on the complement. To see transitivity, take one
endpoint as origin and extend a basis of the span by either proposed
outside vector, then complete to full bases. Since the biases sum to
zero, the sum of their squares outside is at most the sum inside by
Cauchy–Schwarz. The bad contribution is at most

    r 2^(−3r) · O(2^(2r) r²/m) = O(r/m).

Adding over at most 2^q leaves proves the bound. A nontrivial tree
pays at least one comparison, so q ≤ (1−ε) log m gives vanishing
rate. For private coins apply the same inequality to each fixed
tree, assigning zero cost and gain to depth zero.

## Exact recovery without learning the order

Learn one affine bit on all points by using all m anchors in the
batch above, or by using zero and all m input coordinate vectors
for any chosen direction v. Having learned l < m bits, choose a
nonzero v in the common kernel of their linear parts. Such a vector
exists by dimension. The leading one of Uv is a fresh row. Repeat.
After at most m(m+1) comparisons we know every output bit as a
function of x, in an unknown permutation. Counting ones suffices.

For a lower bound consider the ball W of points with at most d ones.
The answers are uniform on its affine orbit. For nonzero v, the
overlap |W ∩ (W+v)| is largest exactly at weights one and two
(for m ≥ 3). Indeed it depends only on the weight. Adding a flipped
coordinate cannot increase it. At each setting of the other bits,
write a ≥ b and c ≥ e for the two pairs of ball indicators before
and after the existing flips. The drop is (a−b)(c−e) ≥ 0. It is
positive somewhere exactly when both other strings can have weight
d. This requires an even number of existing flips, and then one
can put ones on half the flipped and half the unflipped positions
among the other m−1 bits. Hence the drop from one to two is zero
and from two to three is positive.

An affine stabiliser of W must therefore map each coordinate
direction to a vector of weight one or two. There are at most
2^m (m + binom(m,2))^m such maps including translations. The
affine group has at least 2^m (2^(m−1))^m elements by choosing
independent columns successively. The orbit has log size at least
m² − O(m log m). A binary comparison tree must convey this many
bits in expectation by the prefix-code bound. Fixing private coins
and averaging gives the same for zero-error randomised algorithms.

## Checks and limits

[AffineOrder.lean](../../LinearMatroid/AffineOrder.lean) proves the
lexicographic polynomial separation rule by recursion on Boolean
functions, the direction comparison, the overlap inequality and
some second-moment algebra. The polynomial representation and
invariance, probability argument and orbit count remain written
proofs. [The checker](../../scripts/check_affine_order.py) compares actual binary
column scans with recovery, enumerates all 1,344 affine orders in
dimension three and checks the batch posteriors there. It also
tests random larger maps and the ball overlaps through m = 9.

The affine promise is essential to this recovery algorithm. Nothing
here gives it access to the hidden map on general matroid inputs.
