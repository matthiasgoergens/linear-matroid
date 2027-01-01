# Two drops can still need almost every copy

[Two rounded ranks](../repair/RANK_LADDER.md) solve the weighted selection example in two ordinary calls of square-root total volume without fixed per-key allowances.

[Exact merging by marginal drops](DROP_MERGE.md) gives expected
O(n H log₂²(2HD)) comparisons for arbitrary submodular greedy
increments, with H = 1 + log* n and at most D ≥ 1 strict drops
per key along any chain. This avoids a dependence on copy counts.

Take N keys of mass m and N of mass m+1, m ≥ 2 fixed and N even.
Give each key that many copies in a uniform matroid of rank half
the total n = (2m+1)N. Its grouped rank is

    f(S) = min(n/2, mass(S)).

**Theorem.** As N grows, any [single exact helper](COUNT_COVER.md)
for all orders needs at least n − o(N) copies. The same holds for
a fixed batch of helpers charged by total copies, by adding ranks
(or just applying the nested test to their sum).

Yet every marginal drops at most twice. For a key of mass w it is
the residual capacity clipped to [0,w]. Each step consumes at least
m and the open interval (0,w) contains at most one residual along
a chain. The sum of drop heights is at most 4N. Thus even the ratio
of optimal helper cost to summed heights is unbounded. Compare the
[aligned case](TWO_DROPS.md), where two copies per key suffice.

The problem itself takes linear comparisons. Select a median key,
partition by it, sum masses on the cheap side and recurse only on the
side containing the capacity boundary. This example separates learning
a small helper from using the structure of the problem directly.

## Why the slope matters

Let g be the helper rank on groups. Its marginal for key x lies
between zero and its copy budget. At every strict drop of f_x on
nested sets, g_x must strictly drop too. Otherwise sliding x across
the intervening keys preserves the entire helper vector.

Suppose arbitrarily many keys of each type have budgets bounded by
a fixed C. We will find a finite grid where g depends only on the
two counts i,j and the cut falls on the line

    m i + (m+1) j = (2m+1)L.

On that grid write h(i,j) for g and (a,b) for its two forward
differences. These are integers in [0,C], nonincreasing in both
indices. Across every integer point on the line both must decrease
when moving from just southwest to just northeast.

The obstacle is geometric. Somewhere on either side there are two
flat regions of the gradient running alongside the line. The change
in gradient must be perpendicular to it. An integer vector with
this property and positive coordinates is at least (m,m+1).
We give the finite argument, including how long the regions must be.

## Extracting the grid

Prescribe any large L, using 2L keys of each type. First choose a
large reservoir of bounded-budget keys of each type, of size depending
only on L and C. Reserve N/2−L **other** keys of each type as a
fixed prefix F, possible for sufficiently large N. Subtract g(F)
from g after adjoining F. On reservoir subsets of size at most 4L
this takes values in {0,…,4LC}.

Homogenise by the finite Ramsey argument. Pair up the reservoirs.
Colour each k-subset of pair indices, for k=1,…,4L, by the tuple of
values obtained by choosing one key from each indexed pair, in all
binary patterns in index order. The number of colours is bounded
independently of N. Thin successively to 4L indices homogeneous
for every k. Use only first-type keys from the first 2L indices
and second-type keys from the rest. Every subset now has pattern
first-type then second-type, so its value depends only on i,j.
This gives the grid [0,2L]² with precisely the residual cut above.
Diminishing returns in the same coordinate uses two distinct unused
keys of that type. Work strictly inside the grid below.

For completeness, the finite thinning fact follows by induction on k.
For singletons use pigeonhole. Otherwise pick the first index and
thin the tail so every (k−1)-set there forms the same colour with
that index, by induction. Repeat on the remaining tail enough times
to get the required number of picked indices with one common colour.
Every k-set among those picks has the colour of its first index.
All required starting sizes are finite by working backwards.

## Two parallel segments

Write e=(1,1), v=(m+1,−m), and z_t=(L,L)+tv. Use t=1,…,T.
Write G for the gradient pair. For every positive integer r,

    G(z_t − r e) > G(z_t + r e)                   (both coordinates)

whenever these points are interior. Indeed the two contexts can
be taken nested, avoiding the tested key. Its target marginal falls
from full to zero, so the helper must change.

Set Q=(C+1)^4, s=4C+1 and R=1+4(m+1)Qs. Take J=16C+4
scales r=1,R,…,R^(J−1). Choose T ≥ 8 Qs R^J and then L large
enough for every point and offset used here, for instance
L=2(m+1)T+2R^J+10.

Call t stable at r if G(z_t ± r e) equals G(z_t ± Rr e)
for each sign separately. For fixed t at most 4C scales fail,
by monotonicity and integrality of four coordinates. Some scale
has more than half the indices stable. Colour stable indices by
the two gradient pairs (at most Q colours). There are two of the
same colour separated by k with

    4Cr < sr ≤ k ≤ 4Qsr.

Split indices by residue modulo sr and then into chunks of 4Q
consecutive members per residue class. If each chunk, including
the final short ones, had at most Q stable members, there would
be at most T/4 + Qsr < T/2 stable members. Two in one chunk
therefore share a colour.

Call the points z and z'=z+kv. Let (a,b) be their common southwest
gradient and (c,d) the northeast one. From z−re to z'−re walk
down first, then right. Every vertex is coordinatewise between
z−Rre and z'−re, since mk ≤ (R−1)r. Thus the gradient is constant
(a,b) on this walk. From z+re to z'+re walk right first, then
down. The bounding corners are z+re and z'+Rre, giving (c,d).
For downward edges use the forward difference at the lower endpoint.

The changes in h on these walks are respectively

    k ((m+1)a − mb),    k ((m+1)c − md).

At each end the northeast height minus the southwest height is
in [0,4Cr]. The changes thus differ by at most 4Cr < k. Both are
integer multiples of k, hence equal. Consequently

    (m+1)(a−c) = m(b−d).

Both drops are positive, so a ≥ m and b ≥ m+1 by coprimality.
[Lean](../../LinearMatroid/SlopeGap.lean) checks the integer obstruction
for the first coordinate from the four endpoint heights, error
bound and affine walk equations. The grid and stability arguments
are written proofs.

## Total cost

Consider only helpers of cost at most n, since the original achieves
n. At least half the keys of each type have budget at most
C=2(2m+1). If unboundedly many first-type keys had budget below
m, use only those in the first reservoir and bounded keys in the
second. The resulting a ≥ m is impossible. Interchanging which
reservoir has deficient budgets gives the same contradiction using
b ≥ m+1. Thus only O_m(1) keys can be deficient, proving even
n − O_m(1) cost. All constants can grow extremely fast with m.

## Even approximate helpers can need nearly all copies

Suppose counts are predicted from the helper with fixed per-key
absolute error allowances e_x, valid on every order. With total
allowance E < mN/4, the helper cost is at least

    n − 2E − O_m(1).

Indeed call a key of mass w protected when 2e_x < w. In the proof
choose reservoirs of protected keys only. At the two diagonally
shifted contexts the true marginal changes by w. If the helper
marginal were constant, sliding would give two orders with identical
helper vector requiring predictions more than 2e_x apart. This
is the only strict-drop test needed in the grid proof.

There is one qualification to the reservoir argument. We need
many protected keys of **both** types. For E < mN/4, fewer than
N/2 keys are unprotected, so taking the budget cutoff C=4(2m+1)
leaves at least N/4 bounded protected keys per type. Thus only
O_m(1) protected keys can be deficient. The unprotected keys have
total mass at most 2E, giving the bound. We assert it only in
this small-error regime. In particular E=n/1024 cannot buy a
helper of size n/16 on this family without preparation.

This concerns simultaneous per-key bounds. A single bound on the
sum of errors on each order can be weaker, since different orders
can realise the worst errors at different keys.

### Aggregate error escapes the obstruction

One copy per key actually gives total error at most N/2 here.
Solve uniform rank N on the 2N keys. Predict full mass on those
N winners and zero elsewhere. The predicted total lies between
mN and (m+1)N, within N/2 of capacity. Both vectors fill an initial
segment in key order with at most one fractional key (partly filled
in integer copies), so the absolute difference of their totals
equals their entire ℓ₁ distance. For m ≥ 256 this meets both the
n/16 helper and n/1024 error budgets. Symmetric-copy repair permits
the wrong predicted total. This led us to look for other ways
errors can cancel, including [sampling constraints](../adaptive-tests/ATOM_PILOT.md).

## A fixed first round cannot ensure a small helper either

For any fixed linear comparison budget on the 2N keys, there is
a transcript on which a subsequent single exact helper still costs
Ω(mN), with a constant depending on the first-round budget.
Take a balanced independent set in the fixed comparison graph.
If it has at most KN edges, discard vertices of degree greater
than 8(K+1), losing at most N/4 vertices in total. Greedily choose
q even vertices of each type, deleting neighbours as we go, with
q the largest even number ≤ N/(8(8(K+1)+1)). There is room for
both choices. Put the selected keys in the middle, preceded and
followed by (N−q)/2 other keys of each type in fixed orders.
Every middle permutation gives identical replies. Contract the
fixed prefix and restrict to the middle in the helper. Its increments
there must determine the middle target, since all other increments
are fixed. Apply the theorem with q in place of N.

Here K is fixed before choosing m. For a budget measured in total
copies n, K may grow with m and this last estimate weakens.
Adaptive selection escapes the argument altogether.
