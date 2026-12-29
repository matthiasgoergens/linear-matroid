# Charging global changes to distinct local changes

[A suffix-minimum scan](WINDOW_DECODER.md) pays once per wrong count or exceptional label. A quotient-chain bound solves every window component of bounded rank or corank in linear total comparisons.

[Exact decoding on overlapping antichains](ANTICHAIN_LIFT.md) leaves a
quantitative question. Can many global memberships change while only
a few local memberships change? Here is a distance bound for interval
orders and, more generally, for any tree of the overlapping splits below.

For strict cheap-first orders p,q let d(M) count winners in p that
lose in q. Each child uses the same orders restricted to its labels.

**Theorem.** Partition the labels as L,W,R. In both orders every
L precedes every R. W may interleave arbitrarily. Then

    d(M) ≤ d(M ∖ R) + d(M / L).

Stronger, inject the global losses into the disjoint union of local
losses. A charge can go from x to y only if

    p(y) ≤ p(x)  and  q(y) ≥ q(x).

Here positions start at the cheap end. Either copy of a shared label
may receive a charge. The orders need not cut W at the same place.
There is no payment proportional to |W|.

## Why local agreement on a label is insufficient

Take the uniform rank-two matroid on a,b,c,x, with just a < c
known. Its maximal connected antichains have local problems
D = U(2,{a,b,x}) and C = U(1,{b,c,x}). Compare the orders

    p = b x a c,     q = a c x b.

Globally x wins then loses. Locally x always wins D and always
loses C. However b loses in both local problems, so it can pay
for itself and for x. The distance bound is tight here.

## Proof

Write G,D,C,H for greedy membership in M, M ∖ R, M / L and
(M / L) ∖ R respectively. In either order cut just after the last
L, using the empty prefix if necessary. Call labels before the cut
early and the rest late. On W we have C ⊆ H ⊆ D by diminishing
returns. Moreover

| position | global bit | auxiliary bit on W |
| --- | --- | --- |
| early | G = D | H = C |
| late | G = C | H = D |

Indeed an early test has encountered no R, and a late test has
encountered all L. These statements use greedy rank increments,
so contracting L does not require L independent.

Charge each global loss to its own D loss if possible, then to
its own C loss. A loss x still unpaid must be in W, early in p
and late in q. The opposite crossing would already lose in both
children by C ⊆ D. Necessarily D wins x twice and C loses it twice.
Thus H **gains** x from p to q.

Use the [inversion matching](INVERSION_MATCH.md) on H. Match every
such x to a distinct H loss y earlier in p and later in q. Thus
y too is early in p and late in q. In p it wins C and hence D.
In q it loses D and hence C. Its C loss is still available because
the direct charges preferred D. Use this spare copy for x.

[Lean](../../LinearMatroid/OverlapDistance.lean) defines the auxiliary
minor with loops outside W, derives the table from the two order
cuts and rank axioms with monotonicity, and constructs the injection
with the position guarantee. See `separatedCuts` and `charge`.

## Many overlapping groups

Repeat the split independently in each child. Direct sums may also
be separated for free. The injection composes, with positions
measured in the original orders. Even if the split tree depends on
both orders, the inequality holds for that pair. For decoding we
use a public tree valid for every permitted order.

An important case assigns each label x a nonempty integer interval
[aₓ,bₓ] in {1,…,t}. Require x before y whenever bₓ < aᵧ. At time i
use the ordinary minor

    Mᵢ = M / {x : bₓ < i} ∖ {x : aₓ > i}.

Split between times j and j+1 with L ending by j, R starting later
and W spanning the cut. In the left child delete R and in the
right child contract L. Clip surviving intervals to the child's
time range. Induction gives precisely the displayed minors at the
leaves. Thus d(M) ≤ Σᵢ d(Mᵢ). Choosing points stabbing the maximal
cliques of an interval representation suffices if the time set is
first compressed to the ordered list of those cliques. Every pair
of intersecting intervals still shares a time.

For fixed x its local wins form a prefix of its interval. As i
increases, the set tested against x consists of expired labels
and cheaper active labels. This set only grows. Thus if kₓ(p)
counts its local wins, the bound becomes

    |G(p) △ G(q)| ≤ Σₓ |kₓ(p) − kₓ(q)|.

The right side is exactly total local Hamming distance. No order
or basis inside a window needs to be supplied given the counts.

## Approximate decoding and posterior uncertainty

Given arbitrary estimated counts with total absolute error e,
choose a permitted order minimising total absolute discrepancy
from the estimates. Its global basis misses at most e winners by
the triangle inequality. This uses free unweighted search. For
arbitrary split trees use estimates of individual leaf bits and
the same argument. Decode once at the root, so the approximation
factor does not grow with depth.

If h labels must be removed to make the interval promise true,
there is a legal order preserving all other comparisons. Take the
transitive closure before restriction and extend the retained order.
Moving one label changes a greedy basis by at most one exchange,
also in each window containing it. Consequently estimates with error
e against the actual local counts give at most

    e + h + 2 Σ_{x removed} (bₓ−aₓ+1)

global misses. The decoder need not know the removed set. Repeated
occurrences of unreliable labels are a real cost in this estimate.

For any posterior on legal orders let V be the sum of membership
variances. Apply the distance bound to two independent posterior
draws. Expected one-sided distance equals V, giving

    V(M) ≤ Σᵢ V(Mᵢ).

This holds again after any additional comparison transcript.
For example one can stop learning local answers when the remaining
sum falls below n/192 and use the [posterior argument](../prediction/POSTERIOR.md).
A local bit with high variance need not itself reveal a particular
global bit. The inequality controls remaining uncertainty, without
a claim that revealing one window achieves a comparable global drop.

A sufficient target for linear optimisation is expected linear
comparisons to prepare such intervals and estimate the counts with
the expected miss bound above at most n/96 on every minor. Apply
[fresh repair](../repair/PREDICT.md). No bound on the number of
windows is required if their counts can be estimated jointly.
Finding a general cheap estimator and proving the distance bound
for arbitrary maximal connected antichains without duplicating leaves
both remain open.
