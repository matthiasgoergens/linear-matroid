# Charge spectral drift to individual mask bits

[Correlated rare moves](RARE_TREE.md) realise the expensive
regime throughout a random anchor tree for the original ramp test.

The [range test](CHANNEL_RANGE.md) pays for the distance between
spectral scales. We can instead pay for the amount learned about
the **individual mask bits** during the observation interval. This
gives a second test for the residual entropy in the
[retention bound](CHANNEL_RETENTION.md). Both criteria can be
simultaneously costly even for a median split with fair winners.

## Statement

Use the [ramp notation](../general/CHANNEL_RAMPS.md) and the strengthened
[time choice](CHANNEL_RETENTION.md#2-a-second-cap-on-the-prices).
Write p_i for the posterior probability of membership in A and
v_i=p_i(1−p_i)=C_ii. With H₂ in bits put

    D = ∑_i E [H₂(p_i(h))−H₂(p_i(3h/2))],    M = 1+D/W.

This D is a local marginal entropy drop, distinct from the global
split bill. Concavity and the marginal entropy estimate give
1≤M≤O(B). We will find a dyadic ratio z with log₂(2z)=O(B).
The usual prediction guarantee with E u≥Ω(T z³) holds if

    g ≤ c T z⁴/M.                                             (1)

Here and below all constants are absolute. The assertion is a
written proof in the comparison model.

## 1. The ratio controls spectral concentration on individual rows

Use all ramp indices. Choose the **largest** dyadic z≥1 for which,
with a_j=4^j/(4z^16),

    E ∑_{i,j : e_ij≥4a_j} a_j ≥ c₁ W/z.

Existence follows by the [geometric sum](../general/CHANNEL_RAMPS.md#2-select-a-ratio).
There is a largest such ratio since e_ij vanishes for 4^j>m,
so the left side is O(m²/z^16). Crucially, the test includes
all rows before any pruning.

For any dyadic y>z, the expected energy of entries first qualifying
at y is at most 4·2^16 c₁ W/y. This follows by minimality of y
for that entry and failure of the test at y. At first qualification
4^j/e_ij≤y^16. Summing, including the total O(W) energy at ratios
up to z, gives

    E ∑_ij e_ij ln(16·4^j/e_ij) ≤ O(W ln(2z)).                (2)

Terms of zero energy are zero. All expectations here include
t uniform on [h,3h/2].

For a positive semidefinite C define the gap
J(C)=tr(C ln C)−∑_i v_i ln v_i. We claim

    0 ≤ J(C) ≤ 16 ∑_ij e_ij ln(16·4^j/e_ij).

The lower bound is scalar Jensen in the eigenbasis. Write the gap
as a sum of λ U_il² ln(λ/v_i) over eigenvalues λ indexed by l
and rows i of the orthogonal eigenvector matrix U. Discard negative
terms. Assign each λ>0 to the last full ramp j at √λ. Then
4·4^j≤λ≤16·4^j. The sum of λ U_il² assigned to j for a fixed i
is at most 16 e_ij. Also v_i≥e_ij, so the claim follows.

## 2. Drift on a slightly shortened time interval

Keep only scales with a_j≤1 and use upper spectral clip H=16 z^16.
For 0<l<1 define f(0)=0, f'(x)=ln(clip(x,l,H)/H).
The Jensen gap tr f(C)−∑ f(v_i) lies between 0 and J(C),
since both f and x ln x−f(x) are convex. For v=p(1−p) and
F(p)=f(v), at smooth interior points

    F''(p) ≤ 1/v + 2 ln(H/v) ≤ O(ln(2z))/v.

The first derivative is continuous across the clipping points.
Thus F plus a sufficiently large constant times ln(2z) H₂ is
concave. Along the posterior martingale the increase of the
expected sum of F is at most O(ln(2z)) times the marginal entropy
drop.

Fix a small absolute κ>0. By (2) choose a deterministic endpoint
r in [3h/2−κh/z,3h/2] with E J(C(r))≤O_κ(z W ln(2z)).
Consequently the increase of E tr f(C) from h to r is at most

    O_κ(ln(2z) (D+zW)) ≤ O_κ(z² M W).

This bound is uniform in l. As in [the trace argument](CHANNEL_SPECTRAL.md#1-square-root-drift)
the expectation is nondecreasing and its increment pays for
the squared movement of the clipped square root. For any finite
subset of retained scales take l below all their lower endpoints.
The ramps are unchanged by both clips. Apply the ramp contraction,
then increase the finite subsets to exhaust the retained scales.

Use t uniform on [h,r−Δ]. For 0≤s≤Δ≤κh/z the two end intervals
in the integral of the increment give

    E ∑_{j : a_j≤1} ‖R_j(t+s)−R_j(t)‖_F²
         ≤ O_κ(z² M W s/h).                                  (3)

The loss in the original price test from omitting the final
part of the time interval is O(κ W/z), because the expected sum
of the tested prices at each time is bounded by V(h)≤4W.
Choose κ small compared with c₁. Renormalising the time law
costs a bounded factor on all upper bounds, including mean slack
since it is nonnegative. Prices above one could never qualify.

## 3. Finish the prediction

Trim prices at A₀=C₁/(h z⁸) as in the original proof. This keeps
Ω(W/z) expected price and implies log₂(2z)=O(B).
Use d=d₀/z^(3/2), Δ=c₀ h/(M z⁶), μ=c₂ z⁶. Choose c₀≤κ.
By (3) the drift exceptions cost O_κ(c₀ W/(d₀² z)).
Threshold and padding cost O(d log(2z) W)=O(d₀ W/z) and μ/z⁸≤d/2
for small c₂. Now

    μ√Δ / z = c₂√c₀ z² √(h/M).

Thus (1) suffices by the [same interpolation](../general/CHANNEL_RAMPS.md#4-compare-at-the-larger-price).

We check the retention cap since the ratio now uses all rows.
Before any further cut the cap A₀ gives E u≥Ω(hW z⁷).
For 1≤h≤z⁴ this already gives Ω(T z³) by hW≥Ω(T/h).
For h≤1 combine it with the unit cap giving Ω(W/z), and use
W√h≥Ω(T). When h>z⁴ also trim at R=min(1,C₀/h³).
Any discarded qualifying price has v_i≥R. By the
[occupation estimate](CHANNEL_RETENTION.md#1-how-long-does-a-bit-stay-uncertain)
and summing e_ij over j, the lost expected price is at most

    O(W ln(1+h³/C₀)/h) = o_{C₀→∞}(W/z)

uniformly, since z<h^(1/4) and ln(1+x³)/x^(3/4) is bounded.
The two-cap argument gives Ω(W h² z³) as required.

## 4. What survives both tests?

At each node allow either the range or marginal test, with their
own ratios. The same time interval [h,2h] can serve for both.
The split bill above density 1/L on nodes where neither succeeds
is bounded by

    O(E ∑ g min(Q/z_range⁵, M/z_marginal⁴)).

In particular Ω(n log log n) hardness at the stated error tolerance
would require Ω(n log log n) split entropy where **both** Q and M
are Ω(log log n) and both ratios are bounded. This follows by
the [same variance budget](CHANNEL_RANGE.md#consequence-for-the-remaining-entropy).
The term D measures information acquired about the individual
bits, summed with multiplicity even if the bits are dependent.

## 5. An occupation bound for one spectral scale

In fact Q≥Ω(h) and D≥Ω(hW) automatically. For the latter,
the entropy loss rate in nats of a bit is w/(2v), with
w=(C²)_ii≥v² and the fraction taken as zero at v=0.
Integrate over [h,3h/2] and sum. The rate identity follows from
Itô's formula, or by decreasing the regularisation in
[the occupation proof](CHANNEL_RETENTION.md#1-how-long-does-a-bit-stay-uncertain)
to zero and applying monotone convergence to the curvature.

For a=4^j use instead a symmetric concave function vanishing at
the endpoints with negative second derivative a/(a+v)².
Its slope at zero is ≤2 by integrating on [0,1/2] using v≥p/2.
Its value is therefore at most 4v. Since e_ij≤min(a,w/a),

    (a+v)² e_ij ≤ 2(a²+v²)e_ij ≤ 4 a w.

Thus its expected drop pays at least one eighth of the time
integral of expected e_ij. Summing gives E ∑_i e_ij≤O(W/h)
at the uniform initial time, proving the claim about Q.
This argument also gives a bound for intervals chosen without
the row cutoff in the range test.

## 6. A balanced example where both losses occur

Use two disjoint rank-one pairs {a,b} and {c,d}. The prefix A
is {a,c} with probability p<1/2 and {c,d} otherwise. In the rare
case take winners a,c. In the common case take each designated
winner a or c with probability (1/2−p)/(1−p) independently,
using the other member otherwise. Order the prefix before its
complement and the winners first within each part. This realises
the specified greedy basis and gives every label marginal 1/2.
Independent copies concatenate their prefixes, then their suffixes,
to give exact median splits.

Per copy T=H₂(p), g=p/(1−p) and B=Θ(log(1/p)). At every
observation time the posterior covariance of A has rank one.
If x is the posterior probability of the rare event then the trace
is 2x(1−x). The slack is x(1−x)/(1−p), since the two moving
mask bits each have conditional winner probability contrast
of magnitude 1/(2(1−p)), with the same sign as their mask change.
These formulas add across copies. Hence mean slack is at least
W/2, and the required slack estimate forces h≥Ω(T/g)=Ω(B).
Section 5 gives Q,M=Θ(B). Both ratios are bounded since every
nonzero ramp row in a copy has squared norm r_j(√(2x(1−x)))²/2
and the activated price sum at large z is O(W/z^16) by summing
4^j up to 2x(1−x) for each copy.

Thus the two spread conditions and g=Θ(T/B) can hold together.
This gives no lower bound for optimisation. A comparison within
each pair solves the instance. In particular an argument against
such an obstruction will need more than fair winner marginals,
a balanced split and the channel statistics above.

## 7. Exactly the same channel with high connectivity

Keep the **same joint law of the strict order, A and G** on k
copies. Put the a,b labels in X and c,d labels in Y. Instead of
the pair matroid use the rank-2k matroid on 4k labels with just
one additional quota, at most k members of Y. Its rank on a set
with counts x,y is

    r(x,y)=min(2k, x+min(k,y)).

Every proposed G is a basis. With s rare copies the median prefix
has counts s,2k−s, so its rank is k+s, exactly its number of
proposed winners. Scanning the winners of the prefix first takes
all of them, then skips all other prefix elements because the
prefix is spanned. Scanning the remaining winners next completes
the same G. This also works for **any** matroid whose independent
sets contain all independent sets of the pair matroid and are
contained in those of the quota matroid, since the relevant ranks
agree at both extremes.

For every set S the quota matroid satisfies

    r(S)+r(E−S)−2k ≥ min(k, |S|, |E−S|).

To see this take the smaller side. If the complement has rank
2k, the smaller side has rank at least min(k,|S|). Otherwise
the complement has fewer than k elements of X and more than k
of Y. The smaller side then has fewer than k of Y and is independent.
Writing x,y for its counts, the connectivity is
x+y+(2k−x)+k−2k=k+y. Thus even imposing growing connectivity
does not exclude the example. Take p=1/log₂(4k) for large k to
put B on the log-log scale of the input and θ above the density
cutoff.

This strengthens the limitation on tests based solely on the joint
prefix and answer law. The restricted priors still admit a trivial
solution. The designated winner of each pair can be found by
comparing its two members in the supplied order. The quota matroid
also admits a linear comparison algorithm on arbitrary orders
by selecting the cheapest k elements of Y and then the cheapest
2k elements of their union with X.

## Checks

[Lean](../../LinearMatroid/ChannelSpread.lean) checks the scalar occupation
and entropy rate inequalities, fairness and variance arithmetic, and
the quota rank and connectivity inequalities. [Numerical checks](../../scripts/check_channel_marginal.py)
exercise the trace gap, bit entropy and ramp drift inequalities on
finite priors and enumerate the balanced example. The stochastic
and comparison arguments are written proofs.
