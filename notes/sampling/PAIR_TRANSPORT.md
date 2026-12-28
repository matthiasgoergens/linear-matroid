# How far can the survivor set move when we change the sample?

[Four exchange partners](FOUR_PARTNERS.md). When two price orders
have stable random-half filters with small rank deficit, their
disagreements admit four nearly complete inversion matchings with
no edge reuse.

[Group insertions](GROUP_VICTIMS.md) show that repeated samples of
one design must have nearly fixed membership rules if the paid
filter stalls. Here is a sharp bound across designs. One solved
sample even predicts **all completions** of a fresh sample on the
survivors, simultaneously.

Fix any matroid on E, |E|=n, rank k, in a fixed strict order,
minimising. Write F(S) for greedy on S and K(S) for all labels
raising rank over their strictly cheaper predecessors in S. Thus
F(S) = S ∩ K(S). For independent fair masks S,R put

    D = E |K(S) △ K(R)|,    d = k − E r(S).

Purchase F(S) once and recover Z = K(S) by the ordinary linear
expected comparison filter. Independently draw a fair half U of Z
using one coin per member.

**Uniform completion theorem.** The following is an expectation
of a maximum, with no comparisons after the initial filter.

    E max_{T ⊆ E} ( |F(T) △ (T ∩ Z)| − |(T ∩ Z) △ U| ) ≤ D.    (1)

In particular U predicts F(U ∪ A) within D expected errors even
if an adversary chooses A ⊆ E − Z after seeing everything. Deleting
or inserting an element inside U's universe costs one more unit.
This is about free winners in restrictions, with no contractions.

**Changing the design.** After seeing Z choose any matching, and
mark each pair 'together' or 'opposite'. Draw a fresh fair bit for
each pair and each remaining singleton independently, respecting
those instructions. Let T be the result. If b(Z) pairs have **both**
ends in Z then

    E |F(T) △ (T ∩ Z)| ≤ D + E b(Z)/2.                         (2)

The other pairs cost nothing. Even the choices of pairing and signs
may use Z. The coefficient 1/2 is best possible, both for taking
whole pairs and for taking one per pair. Below we exhibit an example
with D = O(√n) and a linear change between designs.

## Two deterministic inequalities

For this paragraph R,T,Z are arbitrary. Put H = K(R). Then

    |F(T) − Z| ≤ |(R − T) ∩ Z| + |H − Z|,                     (3)
    |(T ∩ Z) − F(T)| ≤ |(R ∩ Z) − F(R)| + |(T − R) ∩ Z|
                         + |H − (R ∪ Z)|.                     (4)

For (3) scan R ∪ T. All winners pass against R. Restrict to T.
The old winners in T persist and the number entering is at most
the number of winners removed. Thus the outside count is bounded
by all old outside winners plus the removed inside winners.

For (4) start at R and add T − R. A new winner from outside Z
belongs to H − (R ∪ Z). The number of old winners expelled is at
most the number of new winners. Of the added Z labels, each one
either loses or wins and can pay for one eviction. Hence the bound
on missing Z labels after adding. Deleting R − T preserves winners
that are still present. Both arguments also apply to any cheap prefix.

## One bound for every query

Take R independent of S and U = R ∩ Z. Sum (3) and (4) and move
the cost of changing U to the left. The right side is now independent
of T. Its three terms have means

    E |H − Z| = D/2,
    E |(R ∩ Z) − F(R)| = D/4,
    E |H − (R ∪ Z)| = D/4.

The first uses symmetry. The other two use that i's membership in
K(R) ignores the R coin at i. This proves (1). For (2), conditional
on Z, preserve the U bit of a marked endpoint in each pair meeting
Z, preferring the cheaper endpoint if both are marked. Draw unrelated
bits for pairs missing Z. The required joint law holds and only a
second marked endpoint can differ, with probability 1/2. The choice
of which bit to preserve is just a coupling for analysis.

More generally any distribution on T chosen given Z pays at most
D plus the expected minimum Hamming transport cost from a fair mask
on Z to the law of T ∩ Z. Indeed draw T conditionally on U and Z
by such a coupling. In particular an arbitrary collection of parity
constraints can be imposed free if the projection on Z stays fair
and independent.

## A simultaneous certificate after one small repair

One further solve on the **largest** completion L = U ∪ (E − Z)
makes F(L) ∩ U certified winners for every completion of U. Only
D/2 of U are missed in expectation by (4). The expected rank left
after contracting these common winners in any completion is at most
d + D/2, since E|U| = E r(S). The bound holds for the maximum
remaining rank as well.

This further solve can cost o(n) additional paid labels and expected
O(n) ordinary comparisons when D=o(n). Predict U, use (1), and take
one [repair square](../repair/SQUARE_REPAIR.md) at rate proportional to
√((D+1)/n), capped at 1/2. Its expected child volume is
O(√(n(D+1))). For an implementable rate one may use a promised
upper bound on D, or a slowly decreasing rate along a hard sequence.
These are certificates on the completions. Elements of Z − U were
omitted and restoring them may reverse the decisions.

At the limiting [paid endpoint](../prediction/PAID_DENSITY.md), d and D are o(n)
in expectation by [the boundary argument](MASK_BOUNDARY.md).
In fact a net gain bound g = 2d + V for the basic fair filter plus
V expected distinct evictions gives D ≤ 2√(ng) by the improved
[independent bonus](GROUP_VICTIMS.md). Thus any paired design
with o(n) expected double hits inherits the first membership rule.
This does not give a universal way to buy the first sample cheaply.

## Sharpness even when every design is individually stable

Let m be even. In order take a group A of m pairs, then m labels B,
then 5m labels C. Thus n=8m. Cap the total rank at 2m. Before this
cap allow an independent set to use at most m/2 units, one unit
per complete pair and one per B label. This is a matroid. It is
the union of the partition matroid allowing one per pair, no B and
all C, with a uniform rank m/2 matroid, then truncated. Equivalently
its rank on a set with a,b,c labels of the three kinds and h complete
pairs is

    min(2m, a+b+c, a−h+m/2+c).

This example has no small circuits. Every set of size at most m/2
is independent. It even partitions into four bases by distributing
the B labels evenly and filling each part with distinct pair names
and C labels.

For any of our fair designs let λ = E h. We have 0 ≤ λ ≤ m/2.
Use the deterministic membership rule

    all A, first m−2λ of B, first m+2λ of C,

rounding lengths to integers. For independent fair coins λ=m/4.
For the transversal design on A it is zero, and taking pairs
together gives m/2. Leave B and C independent in these three designs.

**Why the rule works.** It suffices that a,h and the sampled counts
in the two specified prefixes have expected absolute deviations
O(√m) from their means. This holds in the three designs by variance.
It also holds for any independent bounded-size packets, fixed-count
strata of bounded-size packets, or O(m) independent seeds affecting
bounded-size sets of labels. In the seed case each exposure changes
conditional expectations by O(1), so the variance is O(m) by
orthogonality of the successive differences. For fixed counts expose
a uniform permutation per stratum. Two choices of next packet couple
by a transposition, again giving O(1) changes.

Greedy accepts all sampled A except (h−m/2)₊ labels, an expected
O(√m) exceptions. The available B quota is (m/2−h)₊. The total
cap does not interfere on A and B since a−h ≤ m. The B quota
differs from the sampled count in its proposed prefix by expected
O(√m). Both the actual and proposed choices are initial segments
of sampled B, so this bounds their disagreement even if the quota
cannot be filled. Thus the expected absolute deviation of the
number accepted so far from 3m/2−λ is O(√m). The remaining capacity
differs from the sampled count in the proposed C prefix by expected
O(√m), giving the same bound on C errors and final rank deficit.

Consequently each fixed design has L = O(√m) in the notation of
[the variation theorem](GROUP_VICTIMS.md), since q(1−q) is bounded
by the error of either deterministic bit. For independent sampling
D = 2L. Also E|K(S) △ Z₀| = O(√m) for the independent rule Z₀,
by the own-coin identity. The other two rules each differ from Z₀
on m labels. Therefore for either paired design drawn independently
of S,

    E |F(T) △ (T ∩ K(S))| = m/2 + O(√m),
    E b(K(S)) = m + O(√m).

This proves sharpness. It also explains the change. Pairing alters
how many units the first group consumes, moving the cutoffs in both
later groups. Stability within each design does not imply a common
rule. The example has obvious cheap predictions and is not a hard
prior for the paid game.

## Checks

[PairTransport.lean](../../LinearMatroid/PairTransport.lean) proves (3),
(4), the fair coupled bit and the double-hit cost. Averaging, the
algorithmic consequences and the example are written arguments.
Run `python3 -B scripts/check_pair_transport.py` for exact checks of the
two deterministic inequalities for every triple of masks and of
the adaptive maximum in (1) on 259 ordered binary matrices.
