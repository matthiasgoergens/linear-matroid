# Keep local competition together while sampling shared constraints

[Redistributing sampled demand](FACE_REPAIR.md) extends the capacity bound to bounded private blocks. For example, the repeated union can include a private matroid on every block.

[Threshold prediction](PILOT_THRESHOLD.md) gives exact expected linear comparisons with bounded blocks and up to n/L^(1+η) shared resource types for any fixed η > 0, with L = ⌈(1+log* n) log₂(2+2 log* n)⌉.

[Sampling demand on hidden lists](LAYER_DEMAND.md) allows asymmetric
eligibility among winners inside tight layers. It applies to
overlapping quota sets even when the lists are unknown.

[Sampling hidden terms](ATOM_PILOT.md) lets different constraints
balance at a common hidden coordinate, giving a charge based on
the sum of squared contributions there.

[Scaling matroid unions](UNION_PILOT.md) gives expected O(n + P r/√d)
comparisons for the union of d copies of **any** matroid, with union
rank r, H = 1 + log* n and P = O(H log₂³(2H)). The bound also handles
mixtures, charging each winner according to its assigned type.

A [single-label sample](SCALED_PILOT.md) can miss the cheaper member
of each private pair. Sample whole pairs instead. The same idea works
for unequal blocks, coupled by an arbitrary integer submodular cost.
The comparison bound depends on how many hidden coordinates mediate
the interaction. A bound on the number of incidences is unnecessary.

## Result

Partition n labels into blocks b. Let z be a subset of h hidden bits.
Suppose the rank on X is

    r(X) = min_z  g(z) + Σ_b F_b(X ∩ b, z).                     (1)

* g is normalised, monotone, integer submodular.
* F_b is jointly submodular on labels and bits, with visible
  increments zero or one and F_b(∅,z) = 0 for every z.

Indeed these assumptions suffice to define a matroid. Minimising
preserves submodularity by intersecting and uniting minimisers.
The minimum is normalised and the visible increments stay in {0,1}.

Write H = 1 + log* n, B = ⌈H log₂²(2H)⌉, P = B ⌈log₂(2B)⌉ and
T = Σ_b |b|². On every strict order, exact optimisation costs expected

    O(n log₂(2+T/n) + P √(B h T))                              (2)

weight comparisons. Other computation is free. Hence T = O(n) and
h = O(n/(B P²)) suffice for **linear comparisons**. This permits an
unbounded number of private pairs or other local constraints.

For example give each label x a set D_x of eligible resource types.
Take singleton blocks with F_x = [x present] [D_x ⊈ z]. The cost g
may be any integer polymatroid on the types. Modular g recovers the
job model, where [direct scaling](SCALED_PILOT.md) gives a better
bound. A partition into interchangeable classes is another example.
Take one bit per class, D_x just its class, and g the original rank
on unions of classes. To see equality, take the closure of X and put
in z every class entirely in this closure. Each remaining x in X is
a coloop of the restriction to X together with the classes in z.
Otherwise a circuit through x would span an absent classmate outside
the closure by transposition. Thus this z attains r(X), and all z
give upper bounds.

Here is an example with genuine interaction inside blocks. A pair
has one private seat. Each of its two members can alternatively
use a different set of public resources. Use

    F_b(Y,z) = min_{U ⊆ Y} |Y − U| + min(1,|U|) + Σ_{x∈U} [D_x ⊈ z].

The minimum may equivalently range over all U ⊆ b, since intersecting
with Y cannot increase the cost. This makes joint submodularity
immediate by partial minimisation. For fixed z the table counts all
members unable to use a type in z, plus at most one other. With all
public capacities zero the private pairs are solved without any
sampling error. More generally a private matroid rank can replace
min(1,|U|). For modular g this is matroid union with the public
assignment matroid by the [union formula](PROJECTED_VARIATION.md).

## 1. A lower support that works at every prefix

Fix the true greedy basis G. The following fractional prices are only
for analysis. There are nonnegative rational vectors u_b on the bits
and a vector v ≥ Σ_b u_b such that, writing u(z) for a coordinate sum,

    g(z) ≥ v(z),      F_b(Y,z) ≥ |G ∩ Y| − u_b(z).             (3)

Moreover Σ_j u_bj ≤ |G ∩ b|. At **every** true prefix X and every
minimiser z in (1), all these inequalities are tight for Y = X ∩ b,
and (v − Σ_b u_b)(z) = 0.

Here is an elementary proof. Let f be the joint sum before minimising.
The vector (1_G,0) is a modular lower bound since f(X,z) ≥ r(X).
Increase its coordinates one by one as far as possible while keeping
all subset bounds. Each coordinate then belongs to a tight set.
Tight sets are closed under union by submodularity, so the final
vector has full total f(E,all). It is tight wherever the original
vector was tight, in particular on every prefix paired with any
minimiser. At the final prefix this forces every visible coordinate
to remain unchanged.

The final vector is a convex combination of greedy marginal vectors
of f on joint orders. Indeed for any linear functional order its
coefficients decreasingly. The corresponding greedy vector respects
all subset bounds by diminishing returns. It maximises the functional
by telescoping nonnegative coefficient differences against prefix
bounds and using the fixed total. Separation gives the claim, with
rational coefficients by finite rational linear algebra.

Use the same combination separately on each summand. Each resulting
vector is a modular lower bound. Only its own block contributes to
a visible coordinate. The hidden coordinates of F_b are nonpositive
by diminishing returns from F_b(∅,z) = 0. Call them −u_b and call
the g vector v. The joint hidden vector is nonnegative, proving (3).
The total of the local vector is F_b(b,all) ≥ 0, giving the stated
budget. Tightness follows by adding the nonnegative slacks.

## 2. Sample blocks and inflate their contributions

Independently retain whole blocks with probability 1/q, q a positive
integer. Let I_b be the sample coins. On the retained labels compute
greedy increments of

    R_q(X) = min_z g(z) + q Σ_b I_b F_b(X ∩ b,z).

Each increment is an integer between 0 and q. We leave g alone.
Rounding an arbitrary scaled submodular function could break
submodularity. Compare these counts to q times the true winner bits
on the retained labels. Let e_q be the expected total absolute error.

    e_q ≤ √(q−1) Σ_j √(Σ_b u_bj²) ≤ √((q−1) h T).              (4)

To prove this put w = Σ_b (1−q I_b) u_b. Subtract w(z) inside the
minimum. The corrected minimum at a retained prefix X is exactly
q |G ∩ X|. Indeed (3) gives this lower bound with remaining slack
at least (v−Σ_b u_b)(z). For equality take a corresponding original
prefix and its minimiser. The retained blocks have exactly their
original prefix inputs, and omitted summands have coefficient zero.

By [directed variation](PROJECTED_VARIATION.md) removing the correction
changes the greedy counts by at most Σ_j |w_j| in total absolute
value. Along a chain, a modular term can gain at most the sum of
positive coefficients and lose at most the sum of negative magnitudes.
Both joint costs are submodular. Clear rational denominators first.
Each w_j has mean zero and variance (q−1) Σ_b u_bj². Apply Cauchy-
Schwarz first to each expectation and then across j, using (3).
One can replace T under the radical by Σ_b |G ∩ b|², or keep the
individual price norms even when h is large.

## 3. Exact comparison budget

Use nested independent fair thinnings of blocks, q = 1,2,4,…,Q,
where B ≤ Q < 2B. At each level use the symmetric occurrence
[representation](../repair/COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies)
of R_q, with q copies per retained label. Copies have public tie
order and greedy takes an initial segment. At Q solve exactly using
the repeated-key bound below. Expected cost O((n/Q) B) = O(n).

For the ascent q to q/2 let U be the parent label set and S its
thinning. Given the exact child basis, for each parent block b
compute its counts when b is forced present, using the q model
on S ∪ b. These are restrictions of the same occurrence matroid.
For each missing block sort its labels internally. For a label x of
this block let Y be all copies of cheaper labels in b. Let J be the
known sampled basis and J_A its members with keys in A. Run two
[spanning queries](../batches/SPAN_BATCH.md) at x, on sampled keys as columns,
using W = Y and W = Y plus all copies of x. For each use the function

    a_W(A) = rank(W ∪ (J − J_A)) − |J − J_A|

minus its value at ∅. Here rank is occurrence rank on S ∪ b.
As in the [occurrence filter](../batches/OCCURRENCE_FILTER.md#2-how-a-label-uses-the-lemma),
this is monotone submodular by independence of J, complementation
and diminishing returns. It is bounded by q|b|. At the set A of
sampled keys heavier than x the difference of the two unnormalised
values is exactly x's augmented count. Indeed J − J_A spans the
cheaper sampled prefix, even after adjoining Y. A spanning subset
returned by each query suffices to evaluate its value for free.

Putting T_U = Σ_{b⊆U} |b|², these batches cost expected
O(|U| log₂(2 + q T_U / |U|)), including the internal sorts by
concavity of log with label weights. Empty inputs are free.
The perspective of log is concave, so the unconditional bound is
O((n/q) log₂(2 + q T/n)) since E|U| = 2n/q and E T_U = 2T/q.
Summing over dyadic q gives the first term of (2).

For each block its augmented counts ignore its own thinning coin.
Thus the expected total absolute error of the augmented counts on U
relative to q times true membership is exactly 2e_q, by conditioning
on U and then averaging. Round each count divided by two to the
nearest integer for the parent forecast. Its distance from the ideal
parent count is at most the original absolute error, since the ideal
child count is even. The expected error against the actual parent
is therefore at most 2e_q + e_{q/2}. Apply [count repair](../general/KEY_SEAL.md)
at cost O(|U| + P times the error), using fresh coins. The expected
sizes sum to O(n), and Σ √q = O(√B) gives (2). At q = 1 the answer
is exact. No proxy prices or supporting orders are supplied.

## 4. Exact solution with polynomially many copies in H

Here is the repeated-key estimate used at Q. For m ≤ n distinct
keys, at most M ≤ (2H)^d occurrences per key for fixed d, exact
optimisation costs expected O_d(m B) comparisons. Public ties within
each key are allowed. The same holds for normalised monotone integer
submodular greedy increments bounded by M via symmetric copies.

We give the parameter changes to [changing the basis](../general/KEY_FLOOD.md)
because its fixed-error statement alone does not suffice. Set
D = ⌈(2H) M P⌉. In a call on u keys put l = ⌈log₂ u⌉. Use the following cutoff and component limit.

    sort if l ≤ C (2H)
    a = l^t, with t a fixed integer large enough that l^(t−1) ≥ D
             whenever l > C (2H).

Take C large enough depending only on t. Use the same sample rate
1/l. The expected permanent count is at most (1+l)u/(a+1) = O(u/D).
The padded header costs O(ul/a) = O(u/D) bits because each of the
at most u/(a+1) triggers needs O(l) bits for identity and date.
No other part of the replacement or decoder depends on a.

Use c = ⌈log₂(2D)⌉, p = 2^(−c), probe parameter 16c, and c passes.
The bad counts fit in c bits. With v bad groups the message cost
is at most 4cv + O(u/D), by the same Bernoulli masks and geometric
tail code. Thus v' ≤ v/4 + permanent + O(u/D) each pass, leaving
expected O(u/D) bad groups. This pays for the group cover and
triggers. Cost is O(uc²) in expectation. Two descents take size u
to at most log₂ u above a sufficiently large cutoff since t is
fixed. Total internal sizes are O_t(mH), and terminal sorting costs
O_t(mH). The expected bit error is O_t(M m H / D) = O_t(m/P)
by the same projection and trigger argument. Feed predicted counts
to [exact repeated-key repair](../general/KEY_SEAL.md), costing O_t(m) more.
This invokes the already proved repair estimate, whose derivation
does not require this strengthened prediction accuracy.

## Scope and checks

Every matroid has a singleton representation with h = n by taking
g to be its rank and D_x = {x}. The resulting estimate need not be
linear. On a private pair, separate sampling can incur constant
error. A block can instead absorb the entire pair with no hidden
price at all. Finding inexpensive blocks and diffuse supporting
prices simultaneously is the outstanding issue.

[BlockPilot.lean](../../LinearMatroid/BlockPilot.lean) checks the modular
price budget, exactness from a tight lower support, and the projected
directional charge for integer prices after clearing denominators.
The support construction, sampling and algorithmic bounds are written
proofs. Run `python3 -B scripts/check_block_pilot.py` to exhaust block samples
at q = 2, 4, 8 on 500 seeded instances with coverage costs and local
quotas. It checks (4) with the T bound and the per-block augmentation
identity using integer probability numerators.
