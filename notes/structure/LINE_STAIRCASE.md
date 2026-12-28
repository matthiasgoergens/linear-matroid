# Binary matroids at the smallest possible staircase error scale

[Local free product errors](FREE_MERGE.md) add across ordered splits.
Sublinear power bounds on balanced splits give expected linear
comparisons, including for typical random triangular binary matrices
on every weight order.

On 2s labels in a fixed layout let S be the staircase with quota i
on the first i pairs. Layout order and increasing weight order are
different. Write r for the rank function of a matroid N on these labels.

The [previous reduction](STAIRCASE_RATE.md) had r ≥ r_S. Over the
binary field that fails already at eight labels. Reversing the
inequality gives a different picture.

* The least possible maximum absolute rank error of a binary matroid
  on **all subsets** is Θ(√s). The lower bound allows both signs
  of error and any total rank.
* **Exact expected linear comparisons for all binary matroids are
  equivalent to the same bound on binary matroids satisfying**

      0 ≤ r_S(X) − r(X) ≤ 4√s       for every X.               (1)

  We can require exact rank on every layout prefix and **every**
  transversal (one label per pair) to be a basis. We can even
  require, simultaneously,

      (r_S(X) − r(X))² ≤ 512 min(r_S(X), r_{S*}(E−X)).         (2)

  In particular the error is bounded in terms of the smaller side
  of each query, even when that side is tiny compared with s.

These are rank-error lower bounds and comparison reductions. They
do not give a superlinear comparison lower bound. All structural
searches, including finding a successful matrix, are free.

## One extra loss in a short stretch

Suppose for integers e,f ≥ 0 we have

    −f ≤ r(X) − r_S(X) ≤ e.

Take q ≥ 2. Assume **the dual of N** has no U(2,q+2) minor.
This holds over a field of q elements since a projective line has
q+1 points. Then

    s < q (f+1)(2e+f+2).                                      (3)

In fact the upper estimate is needed only on even layout prefixes
and the lower estimate only on S-independent sets. The latter can be
tested just on S-bases by extension and monotonicity of nullity.
For N of rank s one can also assume the line exclusion on N itself.
Apply the result to the dual in reversed pair order. Complementation
turns prefix caps into suffix caps and preserves the signed rank
difference on complementary sets. In particular for binary matroids
with r ≤ r_S we need s < 2(f+1)(f+2).

**Short circuit.** A minor on 2t labels of rank at most t+g,
where t = q(g+1), has a circuit of size at most t.
Indeed its dual has rank at least two. Contract an independent set
down to rank two in the dual, leaving at most t+g+2 labels. There
are at most q+1 nonloop parallel classes. Write L for the total
number of nonloops. The complement among nonloops of each class
is a cocircuit, hence a circuit in a restriction of the original
minor. If all were larger than t, every class would have size at most
L−t−1. Then L ≤ (q+1)(L−t−1), so t+1 ≤ q(L−t−1) ≤ q(g+1), impossible.

**Accumulate losses.** Suppose we have chosen a staircase basis P
of the first p pairs losing at least i ranks in N. Start empty.
Use the next 2t pairs with t = q(e+i+1). Fix the odd labels C
of their second half and make a pool of the first half's odd labels
and the second half's even labels. Any t members of this pool
together with C extend P to a staircase basis through the new block.
In its first half we take at most one per pair, and through pair
t+j we take at most t pool members and j fixed labels.

If P already loses more than i or C adds fewer than t ranks, any
choice suffices. Otherwise r(P ∪ C) = p−i+t. The rank through the
block is at most p+2t+e. Contract P ∪ C and restrict to the pool.
Its rank is at most t+e+i. By the short circuit argument choose t
pool members containing a circuit there. In all cases we finish
with at least i+1 lost ranks. Extending by later labels can never
restore lost ranks.

For f+1 steps the number of pairs required is

    Σ_{i=0}^f 2q(e+i+1) = q(f+1)(2e+f+2).

If these fit, we contradict the lower estimate. This proves (3).
The proof spends more pairs per step as the accumulated loss grows.

## A triangular matrix with prescribed diagonal packets

Split the s pairs into consecutive packets of widths at most m.
Start with a binary representation [I | A], with the two labels
of pair j given by identity column j and outside column j. A is
upper triangular with ones on the diagonal. Inside each diagonal
packet prescribe **any** such triangular matrix. Above these
packets take independent fair bits.

Every transversal is a basis by triangularity, and a layout prefix
of length j has rank ceil(j/2). Thus r ≤ r_S everywhere. For the
probability proof use an equivalent representation. Give **both**
columns of each pair independent uniform coordinates on all rows
in earlier packets, keeping the same diagonal packets and zeros
below them. The identity half becomes a block upper triangular
matrix B with identity diagonal blocks. Multiply by its inverse.
Conditional on B this bijectively permutes the possible fillings
of the outside half with the prescribed diagonal, proving equality
in law after normalisation.

Fix an S-independent set and expose its columns in layout order.
A failure means a column in the span of the preceding exposed columns.
Suppose the j-th column is in a packet after b earlier pairs.
There are at most b+m selected labels through that packet.
At the l-th failure the preceding rank is j−l. Of the 2^b equally
likely columns, at most 2^(j−l) are in that span. Thus the conditional
probability is at most

    2^−max(0,l−m).

For prescribed positions of the first m+a failures, multiply the
bounds, ignoring the intervening success probabilities. This gives
at most 2^−(a(a+1)/2). There are at most 2^(2s) choices of the set
and 2^s choices of failure positions. Taking a = ceil(√(6s)) gives
positive probability that no set loses m+a ranks. It suffices to
consider S-independent sets because every subset contains an
S-basis of its restriction. In particular singleton packets prove
the claimed O(√s) existence bound for every s.

## Making the bound local at both ends

Require each packet of width w to have w ≤ √i at **every** pair
index i it occupies, counting from either end starting at one.
We show positive probability of (1) and (2) together.

For each i ≥ 64 consider only the first i pairs. The previous proof
works with m = floor(√i), cutting the last packet short if necessary.
With a = ceil(3√i), the probability of some independent set losing
more than 4√i ranks there is at most 2^−i. Here and below
independence in the sampling argument means independence in S.

Also forbid any independent set of size j ≤ i/32 within these pairs
whose last selected label belongs to pair i and fails. There are at
least i−√i ≥ 7i/8 earlier-packet coordinates, so for any fixed such
set this costs probability at most 2^(−3i/4). The number of candidate
sets is at most

    64^(i/32) (1+1/64)^(2i) ≤ 2^(i/4),

by weighting each subset by 64 to the negative of its size, and
using (65/64)^32 < 2. The failure probability is at most 2^(−i/2).

In the dual reverse pair order and interchange the labels of each
pair. The matrix is the reversed transpose of A, so it obeys the
same random model. The union of the two bad events over all i ≥ 64
and both orientations has probability below one. No independence
between the events is required.

Now take an S-independent set of size u losing l > 0 ranks. Stop
at its last failure, in pair i. If i ≥ 64 then i ≤ 32u and
l² ≤ 16i ≤ 512u. Otherwise l ≤ i and l ≤ u suffice. Taking an
S-basis of X proves the first side of (2). Duality gives the
other side. Using the full prefix gives (1), also for s < 64
by taking the trivial bound for s ≤ 16 or using the global tail
above together with the vacuous local bound in this range.

## The comparison reduction

Start with any binary matroid M on m labels. In basis coordinates
write it as [I_r | D]. A packet of width m can have diagonal matrix

    [ I_r   D       ]
    [  0    I_(m−r) ].

After earlier packets have been spanned, contract its last m−r
identity labels and delete the first r outside labels. This exposes
M on the other m labels. Arbitrary entries above the packet
disappear on contracting the earlier coordinates.

Use m² singleton pairs at **each** end, and t ≥ m packets of this
type in between. The width condition holds at both ends. Choose any
filling satisfying the bounds, by exhaustive unweighted search.
For the weight order visit whole packets in layout order. Within
a planted packet put the designated contractions first, the real
M instance next and the designated deletions last. Each earlier
packet spans exactly its own and preceding rows. Consequently
the answer contains t independent solutions of M.

By the [interval lower bound](CORE_PRODUCT.md), Q(N) ≥ t Q(M).
Indeed choose independent hardest priors for the copies. Every
comparison involving different copies or padding has a fixed
answer, so the expected internal costs add. Since n = 2(2m²+tm),
the overhead tends to two as t grows. Taking just t=m already
gives constant overhead, n=6m². This proves the comparison
equivalence, even with the supplied representation and pairing.

Conversely the [split-width upper bound](STAIRCASE_RATE.md)
at error d uses O(n(1+C_binary(d))) expected comparisons here.
All private problems and repair calls are minors up to duality
of the input, so their solvers can use the binary rate. The
quota proxy used for prediction need not itself be binary.
At n=6m² our reduction therefore reaches the same size scale
up to constants, since a constant number of weight quantiles
reduces any fixed multiple of m to slices of size at most m.

## Checks and scope

[LineStaircase.lean](../../LinearMatroid/LineStaircase.lean) checks the
parallel-class count, contracted rank and progress inequalities,
induction over steps, exposure exponents, union-bound arithmetic
and transfer to local error. Duality, the structural matroid steps,
probability argument and algorithm reduction are written proofs.

Run `python3 -B scripts/check_line_staircase.py`. The checker tries six
planted packets, tests all internal orders including the Fano
plane, builds 80 successive four-loss examples and enumerates
all 4,096 lifts against all 42 staircase bases on four pairs.
These finite checks do not establish the asymptotic probability
claim.
