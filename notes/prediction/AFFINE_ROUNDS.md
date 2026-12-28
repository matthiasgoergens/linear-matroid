# How many rounds does affine basis recovery need?

On the [binary evaluation matroid](AFFINE_ORDER.md#labels-columns-and-orders)
let n = 2^m, m odd. Promise that the order is lexicographic on
the keys Ux+b for an unknown invertible binary matrix U and
translation b. The optimum contains exactly the labels with a
majority of zero key bits. We need only the unordered basis.

In a round all comparisons must be chosen before any reply from
that round. For every 1 ≤ r ≤ m the optimal cost with at most r
rounds is

    Θ(m² + m 2^(m/r)).

The upper bound is deterministic on every promised input. The
lower bound holds even in expectation under the uniform affine
law for always correct randomised algorithms. The constants are
uniform in r. In **one round** the exact cost is m(n−1).
Two rounds already give o(n), and Θ(m/log m) rounds suffice and
are necessary to reach O(m²).

These results concern the promise. Even with the same unweighted
matroid, an arbitrary order need not have affine keys.

## Reading one subspace

For a nonzero direction v the comparison of x and x+v reads
the affine bit at x of the first coordinate where Uv is one.
Call this function fᵥ. We know its linear part takes v to one.

If v lies in a w-dimensional subspace W, w comparisons recover
fᵥ on W. Query at zero and at all but one vector of a basis of
W, omitting a vector used in v. Linearity and the known difference
on v give the omitted value. Taking W to be the full space and
trying every v gives the one-round upper bound.

For a k-dimensional V inside W, the nonzero directions in V
expose precisely k distinct output coordinates. Indeed intersect
V successively with the kernels of the rows of U in output order.
A dimension drop is exactly a first difference realised by some
v, each drop costs one dimension, and the final dimension is zero.
The dropping rows are independent on V, since each is nonzero
on a vector killed by all its predecessors. We can distinguish
their affine functions already on W. Retain one direction per
distinct function. No output index has to be determined.

## Finishing the previous batch while starting the next

Split m into r positive batch sizes differing by at most one.
At the start of a round some coordinate functions are known
everywhere. There are also p pending functions from the previous
round, with representative directions and values on that round's
working space. For the next k functions we already have a
k-dimensional V killed by the linear parts of **all** functions
seen so far, including the pending ones. Initially take any
first V.

Let l be the following batch size, zero if this is the last round.
Make both types of requests in parallel.

* Complete the p pending functions on the full input space, using
  their representative directions.
* Except in the last round, extend V to a space W of dimension
  p+k+l in the common kernel of the previously **completed**
  linear parts. This fits since at least k+l functions remain
  unseen. Use all directions in V to read k fresh functions on W.
  In the last round use the full space for W instead.

The k functions are fresh because V kills every previously seen
linear part. After the replies, intersect W with the kernels of
the p just completed and k fresh linear parts. At least l dimensions
remain, still killed by the older functions. Choose the next V
there and keep the fresh functions pending. In the last round
all functions are complete. Count the zeros at each label.

For s = ceil(m/r) the nonfinal working dimensions sum to at most
3m. The final sweep costs at most m(2^s−1), and completions at
most m². Thus total cost is at most m² + 4m(2^s−1). Completing
every sweep immediately on the full space could lose a factor r
in the exponential term.

## One round really needs m queries in every direction

Fix v and choose the first m−1 linear rows with common kernel
spanned by v. Only queries of difference v see the last bit.
There are m dimensions of affine forms vanishing in linear
difference on v, including constants. With fewer than m queries
of difference v there is a nonzero such form f vanishing at
all their endpoints. Choose x with f(x)=1. Choose the first
m−1 translations so that x ties on these bits. Any invertible
completion and the one obtained by adding f to its last affine
bit give identical replies and opposite membership at x. Thus
all n−1 directions need m queries each. For zero-error randomisation
fix coins correct on all finitely many inputs, an event of probability
one.

## Lower bound with several rounds

The [orbit count](AFFINE_ORDER.md#exact-recovery-without-learning-the-order)
gives Ω(m²) regardless of rounds. Assume m/r ≥ 16, as otherwise
this already suffices. Set

    t = floor(m/r) − 1,     d = floor(m/(16r)),
    Q = floor(r(d+1) 2^t / 128).

We show that even with a budget of Q comparisons only a small
fraction of inputs can reach a leaf certifying the exact answer.
The challenge is that a single comparison might look arbitrarily
deep into the key. We track the span of the endpoints of such
comparisons.

### An exposure experiment

Fix a deterministic strategy, stopping if a batch would exceed
the total budget Q. Pad with empty batches to r rounds. Extend
the strategy arbitrarily on impossible histories. Use augmented
vectors (x,1) for endpoints and (v,0) for differences. Generate
an infinite sequence of independent uniform linear forms on
the augmented space. The first m forms, conditioned on invertibility
of their ordinary linear parts, are exactly the promised law.
This conditioning costs at most a factor four in probabilities.
On other inputs the infinite order is well defined almost surely.

Maintain a revealed prefix of whole forms, initially empty, and
a subspace S, initially zero, on which **all future forms** have
been revealed. This is private to the analysis. Outside S each
future form is still independently uniform subject to its revealed
restriction. We use ordinary linear extension of forms here.
Equivalently one can generate the infinitely many restricted
values lazily. The strategy only sees comparison replies.

For a batch of size qᵢ, reveal t more whole forms, then as many
extra forms as needed until both conditions hold.

1. The full prefix kernel intersects the old S trivially.
2. At most d of this batch's differences are still killed by
   the full prefix. Ignore self-comparisons.

Call the number of extra forms eᵢ. Add both augmented endpoints
of each still unresolved comparison to S. Reveal every future
form on the enlarged S. This suffices to answer the batch. The
prefix stopping rule and choice of added endpoints use only the
old information and the newly read prefix. So the conditional
uniformity invariant holds again. Each round adds at most 2d
dimensions.

### Expected cost in extra forms

For condition 2, any surviving difference outside old S has
conditional probability at most 2^(−t−j) of surviving t+j new
forms, given the entire history at batch entry. Thus by Markov
the probability that more than d such comparisons survive is at
most qᵢ 2^(−t−j)/(d+1). Differences in old S need no separate
bound once condition 1 holds.

For condition 1 we must condition **one step earlier**. At the
preceding enlargement, just before revealing the future forms on
the new S, let D be the intersection of the then current prefix
kernel with that new S. It meets the pre-enlargement space only
at zero by condition 1. Hence its dimension is at most 2d by
projection to the quotient. Each nonzero vector of D is outside
the pre-enlargement space, so it survives the next t+j forms
with probability 2^(−t−j). A union bound gives 2^(2d−t−j).
This event makes no reference to the next queries. In particular
we do not condition on their choice in this estimate. The first
batch starts with zero space.

Summing both unconditional tail estimates over j ≥ 0 and over
the rounds gives

    E Σ eᵢ ≤ 2r · 2^(2d−t) + 2Q / ((d+1) 2^t) ≤ r/32.

Here t−2d ≥ 7. With probability at least 31/32 the extra total
is less than r. Then the full prefix has length below m, since
r(t+1) ≤ m. On conditioning on invertibility this good event
still has probability at least 7/8.

### An unseen last-bit change

On that event S has dimension at most 2rd ≤ m/8. Consider affine
functions of the first m−1 key bits. As functions on the input
they form a space of dimension m. Vanishing on S imposes at most
m/8 equations on the augmented linear forms. Some remaining
function f is nonzero at a tied prefix. Indeed the strings of
length m−1 and weight (m−1)/2 affinely span the parity hyperplane
of that weight. Swapping a one and zero realises every two-unit
difference, spanning the even subspace. Only one dimension of
affine functions vanishes on the entire slice.

Add f to the last key bit. Invertibility persists. Every comparison
resolved by the prefix is unchanged, and both endpoints of every
other comparison are in S. Thus the entire adaptive transcript
is identical. Some label with a tied prefix changes membership,
so the strategy cannot have certified the answer.

It follows that an always correct strategy exceeds Q comparisons
with probability at least 7/8 under the promised law. Fixing coins
as before proves the expected lower bound. Since Q is of order
m 2^(m/r), this completes the tradeoff.

## Checks

Run `python3 -B scripts/check_affine_rounds.py`. Each batch is fixed before
the comparator returns any replies. The checker tests every budget
from 1 to m on all 1,344 affine orders in dimension three and on
48 sampled orders in dimensions 1, 5, 7 and 9. It checks the stated
upper budget and exact count for one round. Its explicit truth
tables are for small-instance testing.

[AffineRounds.lean](../../LinearMatroid/AffineRounds.lean) checks the
kernel injection, working dimension budget, tail arithmetic and
last-row dimension inequalities. The adaptive exposure argument,
linear algebra interpretation and correctness of the implementation
remain written proofs and executable tests.
