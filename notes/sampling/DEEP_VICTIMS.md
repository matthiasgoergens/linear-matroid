# A bounded number of insertions finds almost every unstable survivor

[Trimming the replay experiment](TRIM_REPLAY.md) lowers sufficient retention to 70.95% and gives a numerical barrier at 70.94%.

**Sufficient retention on two bases drops from 72.7% to 71.1%.**
On each matroid presented as two disjoint bases of size r, choose
r labels X and a matroid Q on X whose greedy losers are all global
losers. If this takes expected O(r) comparisons on every order and

    E rank(Q) ≤ 0.289 r,

then every matroid admits exact Las Vegas optimisation in expected
linear comparisons. In particular it suffices to name at least
0.711 r labels in expectation on the other side that all win after
deleting the unnamed labels of that side. Contract the named labels
in this restriction to get Q. The construction of such certificates
in general is still open.

The change from [matched rates](MATCHED_RATES.md) is to pay a tiny
amount of recursive volume for [all bounded releases](../projections/SMOOTH_COLOURS.md).
One sample answer can then reveal almost every loser whose fate
depends appreciably on the sample. The number of insertions is a
constant independent of n, potentially enormous.

## 1. A pointwise filter theorem

Fix any matroid, strict cheap-first order and independent sampling
coins of rates pᵢ in [a,1−a], with fixed 0 < a < 1/2. Let Kᵢ(S)
indicate that i raises rank over its cheaper sampled predecessors.
Write fᵢ = E_S Kᵢ(S). For any fixed η > 0, given the exact sample
answer we can certify losers leaving at most

    Σ_{i : fᵢ ≥ 1−η} fᵢ + 2ηn                                  (1)

expected unclassified labels. The additional cost is expected
O_{a,η}(n) comparisons plus ordinary exact calls of expected total
size at most ηn. We need neither the fᵢ nor any order information
from inside the sample solve. The statement holds for every order.

**Why a bounded witness suffices.** For coin j let Iᵢⱼ be the
probability that setting j to one changes Kᵢ from one to zero,
over the other coins. It vanishes for i=j. One insertion can
displace at most one sampled winner, and the change at i ignores
coin i. Consequently

    Σᵢ pᵢ Iᵢⱼ ≤ 1,        Σᵢⱼ Iᵢⱼ ≤ n/a.

At most ηn labels have total influence over 1/(aη). By the
Boolean lemma below, for every other label with fᵢ < 1−η there
exists a fixed set of at most h = h(a,η) coins such that forcing
them all present makes the probability of survival at most η.
We do not need to find that set. Search simultaneously for all
losses possible after at most h insertions, also adding i itself
if necessary. Ordinary sample rejections and all these losses are
global losses. On the near-certain labels count at most their
ordinary survival probabilities. This gives (1).

**How to search.** Delete the rejected sampled labels. The
remaining sampled winners B span every sampled price prefix using
their own prefix, so deleting those rejections preserves the other
decisions after any insertions. Extend B to a basis B' using fresh
parallel copies of original labels, all priced after every original.
This works even when the sample does not span. Keep only B' and the
unsampled originals D. The reversed dual has reference basis D.

Releasing J ⊆ D means contracting D−J in that dual. Its free winners
are precisely the losers on B' ∪ J in the primal. The expensive
copies cannot change any real decision. Thus the union through
release size h+1 covers the desired witnesses, including those
for absent labels. Apply the paid release theorem with budget η/2
per input label, since the padded size is at most 2n. Ignore copy
reports and include the originally deleted sample rejections.
Any extra real reports are safe by the upper inclusion of the
release theorem. The witness count used for (1) is deterministic
given S and the order, regardless of those extra reports.

## 2. The Boolean lemma

Here is a proof of the bounded-influence junta approximation needed
above, to specify the uniformity in the possibly different rates.
A decreasing Boolean function F of independent coins in [a,1−a],
of total influence at most C and mean below 1−η, has a set J of
bounded size depending only on a,C,η with E F(S ∪ J) ≤ η.

Use the orthonormal products of the centred variance-one coins Xᵢ.
For a polynomial g of degree at most d in these coins,

    ‖g‖₄² ≤ (2c)^d ‖g‖₂²,        c = max(4,1/a).

Indeed for a single such X, |X| ≤ √c, so its third moment squared
is at most c and its fourth moment at most c². Expansion gives
E(A+XB)⁴ ≤ (A²+2c B²)² by bounding the mixed cubic term with
2A²B² + 2c B⁴. For polynomials A,B of the other coins take the
L² triangle inequality on A²+2c B², then induct on the number
of variables with degree bounds d,d−1 on A,B. Constants are immediate.

Write Iⱼ for the flip probability. The squared Fourier mass of sets
containing j is pⱼ(1−pⱼ) Iⱼ by taking the difference of the two
slices and using Parseval. Thus degrees above d have mass at most
C/d. The mass through degree d containing j is at most

    (2c)^d Iⱼ^(3/2).

Indeed it is at most the squared L² norm of the slice difference
projected to degree at most d−1. Pair that projection with the
difference itself, use Hölder with exponents 4 and 4/3 and the
fourth moment bound. The difference has absolute value one on
mass Iⱼ and zero elsewhere.

Keep J = {j : Iⱼ ≥ τ}, of size at most C/τ. The squared error of
conditional expectation on J is at most C/d + (2c)^d C√τ by
summing the discarded mass. Choose d large and then τ small to
make it below η². With Z = E[F | coins in J], this error is
E Z(1−Z), while E(1−Z) > η. Some setting therefore has Z ≤ η.
By monotonicity setting every retained coin to one works as well.

## 3. Use the posterior floor instead of one-bit victims

On a rank k problem of size n suppose every restriction admits
expected bit error at most 0.289 plus arbitrarily little as a
fraction of its size, at linear expected comparison cost. Use the
[rate preparation](MATCHED_RATES.md#2-choosing-the-rates-before-the-final-sample)
unchanged with this accuracy. Given its transcript H put

    Yᵢ = Pr[Kᵢ(S) = 1 | H,S],     qᵢ = E_S Yᵢ,
    eᵢ = E_S min(Yᵢ,1−Yᵢ),      pᵢ⁰ = min(1,1.1 qᵢ).

For any fixed ζ > 0 the preparation gives E Σ |pᵢ−pᵢ⁰| ≤ ζn
and E Σ pᵢ(eᵢ−0.289) ≤ ζn. This is exactly the decision replay
step with the advantage changed from 0.227 to 0.211. Also
Σ pᵢ qᵢ ≤ k by expected sampled rank. Fix H and suppress subscripts.
Average over the hidden order π conditional on H and define

    z = E_π [ f · 1{f ≥ 1−η} ].

We have z ≤ q and E_S (z−Y)₊ ≤ η. Indeed the near-certain orders
alone give a contribution to Y whose expected shortfall from their
total probability is at most η. Their posterior mass before the
fresh coins is independent of S.

If z ≥ 1/2, take e' = 1−q ≤ e+2η by the shortfall bound.
Otherwise take e' = e+2η. In that case

    (1−z)e' ≥ z(1−q),

since z(1−Y) ≤ (1−z) min(Y,1−Y) + (z−Y)₊ pointwise. These
inequalities express the advantage of seeing the sample when the
surviving mass has a nearly constant lower bound.

The [Lean scalar bound](../../LinearMatroid/DeepVictims.lean) is

    1−z−p⁰ + 1.87(p⁰q−0.289) + 1.1 p⁰(e'−0.289) ≥ 0.0003.     (2)

For detail, when z ≥ 1/2 substitute 1−q and use z ≤ q. When
z ≤ 1/2 and q ≤ 0.45 use 1.21q(q−e') ≤ q−z. Both give
quadratics. In the remaining low-z case, for s² ≤ u ≤ 1.1p⁰(1−q)
we have 1−z+1.1p⁰e' ≥ 2s−u by completing a square in 1−z.
Use (u,s) = (0.29,0.538), (0.25,0.5), (0.19,0.43) on the
successive intervals with endpoints 0.45, 0.6, 0.7, 0.8. Above
0.8 use 1−z ≥ 1/2. The proof uses exact rationals.

## 4. Pay for every request

Let gain count certified losers less the sample size and all extra
release call sizes, in expectation. By (1) this is at least
E Σ(1−zᵢ−pᵢ) − 3ηn. In (2) replace e' by e at loss at most
2.2η per label, then replace p⁰ by p at loss at most 3|p−p⁰|.
Summing and using the two preparation inequalities gives

    gain ≥ 1.87(0.289n−k) + (0.0003−5ζ−6η)n.

Take η = ζ = 10⁻⁶. This leaves strict slack above n/4000 in
the last term. Use the [same finite minimax step](MATCHED_RATES.md#6-from-a-prior-to-every-input)
with payoff the number of real losers witnessed by at most h+1
insertions plus original rejections, counted once, less sample
size and the uniform ηn release allowance. This payoff depends on
the order and sample alone. Coupling product coins permits rounding
rates to a fine rational grid within the slack, keeping them in
[a/2,1−a/2]. Choose h initially for that wider rate interval.
Thus the gain bound with n/4000 holds on every order.

For the two-base claim predict the complement of X. Each miss is a
Q winner, so expected bit error is at most 0.289. [Shared padding](../structure/SHARED_PADDING.md)
supplies the restriction predictor. Apply the gain bound conditionally
on Q, then average. There is at least r/4000 expected surplus. Use
the reversed dual of the [two-base reduction](../projections/PARTIAL_STEP.md)
and recurse on every paid request and the residual. Total expected
child size is at most (1−1/16000) times the parent size. Generate
the tree with mathematical answers first. Summable expected size
gives almost sure termination and expected linear comparison cost.
The auxiliary calls can exceed the parent size individually.

The [hidden-cut argument](BUCKET_PATCH.md) also carries over with
0.289 replacing 0.273 and required prediction score 0.422r.
The [test](../../experiments/deep_victims.py) compares explicit binary
dual releases with direct insertions through size three. Lean checks
the fourth moment scalar inequality, posterior chord, numerical
margin and final slack. The Fourier, matroid and recursive arguments
are written proofs. This is a comparison bound only.
