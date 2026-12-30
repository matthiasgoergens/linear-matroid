# A sorted sample recovers hidden blocks of varying sizes

[Arbitrary quota denominators](../projections/QUOTA_GRID.md) now give expected linear comparisons for h ≤ n/F¹²⁰⁰ in this entire model.

[Two sampling rates](../projections/UNBOUNDED_UNIFORM.md) improve the asymptotic linear regime for unbounded uniform blocks when quota fractions have a fixed common denominator.

[Transferring local solvers](FLAG_TRANSFER.md) extends this approach to blocks with internal dependencies using one repaired count per median.

A deterministic linear-comparison predictor can use an ordered
partition that it never receives. Its blocks may have **different
sizes and quotas**, including nested alternatives across possible
descriptions. The proof improves the outlier allowance in the
[extrema algorithm](UNIFORM_SWEEP.md) from a small power of n to
nearly linear. The price is adaptivity, even for bounded block size.

## Result

Fix any matroid on n ≥ 2 labels with unknown strict cheap-first order
and public tie breaking. We count only weight comparisons. A description
is an ordered partition of the labels. Each part is either an exceptional
singleton costing one, or a regular block X with a proposed number a
of winners, 0 ≤ a ≤ g = |X|. Require the fractions θ = a/g on regular
blocks to be nondecreasing. Assign exceptional singletons any intervening
fraction with denominator at most n, for example the preceding fraction
or zero if none precedes them.

In a regular block contract all earlier parts and restrict to X. Write
r_X for this local rank. Charge

    e_X = r_X(X) + a − 2 min_{S ⊆ X, |S|=a} r_X(S).

This is the worst number of wrong membership bits from selecting the
cheapest a labels, over internal orders. The cheapest a contain exactly
their rank in greedy winners. Zero charge means a uniform slice of
rank a. Set e_X = 1 on the exceptional singletons.

Finally charge one per label removed to make the true order visit
the parts in sequence. That is, pay for a minimum deletion set leaving
nondecreasing part indices. The removed labels still belong to their
parts in the rank calculations. Let h be the **minimum total cost**.
Neither h nor any parameters of the partition are given.

**Theorem.** A deterministic O(n)-comparison algorithm predicts a
mask with at most

    O(min(n, √(nh) log₂(2n)))                                   (1)

wrong membership bits on each input. It is exact if h = 0.
If a witnessing description has all regular fractions in [δ,1−δ],
one can use O(h log₂²(2n)/δ) instead. More precisely this latter
bound holds for the cost h of any such witness, even if the minimum
over unrestricted descriptions is smaller, by the last estimate
in Section 5.

In particular **exact Las Vegas optimisation takes expected O(n)
comparisons for h ≤ n^(1−ε)** for every fixed ε > 0. The constant
may depend on ε. There is no assumption on other orders or minors.
The same conclusion follows whenever the error bound is
O(n/(L log₂(2L))) with L = (1+log* n) log₂(2+log* n), by
[single-mask repair](../repair/SAMPLE_POTENTIAL.md) and the
[general terminal solver](../general/FUTURE_TREES.md).
Unweighted enumeration may be exponential.

The algorithm sorts a fixed sample of O(n/log n) labels. It finds
a cheapest description explaining that sample, charging deletions
only on the sample. It then does ordinary linear selection in each
proposed block using the true weights. The sample depends on the
unweighted matroid alone.

## 1. Two estimates from interleaving the descriptions

Let P,Q be any two descriptions each of total block charge at most h.
Write p_i,q_i for their respective fractions at label i. Interleave
the two sequences of complete parts arbitrarily, preserving each
sequence. Maintain the union of processed labels. When a part X
appears, let s of its g labels have been processed already.

The rank increment is at most

    θ(g−s) + e_X − min(θ,1−θ) min(s,g−s).                       (2)

Indeed diminishing returns bounds the increment by the full local
rank minus the local rank of those s labels. Extending or trimming
the s labels to size a gives the upper bound max(0,a−s)+e_X.
Subtracting max(0,a−s) from θ(g−s) gives (1−θ)s for s ≤ a and
θ(g−s) otherwise. The singleton case follows directly.

Write r for the full rank. Both Σp_i and Σq_i differ from r by at
most h, since |r_X(X)−a| ≤ e_X. Merge the two descriptions in
nondecreasing fraction order. The first appearance of each label
is charged its **smaller** fraction. Consequently

    r ≤ Σ min(p_i,q_i) + 2h,
    Σ |p_i−q_i| ≤ 6h,             Σ max(p_i,q_i) ≤ r + 4h.

Now use (2) on any interleaving. The first appearance costs at most
the larger fraction. This proves the universal split budget

    Σ min(θ,1−θ) min(s,g−s) ≤ 6h.                              (3)

This merge replaces the common slope in the earlier sweep.

## 2. Count unordered families, ignoring extreme fractions

Fix a rational 0 < τ ≤ 1/8. Call regular blocks with fractions in
[2τ,1−2τ] middle blocks. We claim that among descriptions of block
charge ≤ h, the number of possible **unordered families of middle
blocks** is at most

    (2n)^O(1+h/τ).                                             (4)

No order of the blocks or their internal labels is counted. Here
are the details, including why a large imperfect slice is affordable.

### A short correction to the fraction vector

On a regular block of fraction θ construct a fractional basis z,
meaning nonnegative coordinates with z(S) ≤ r_X(S) for all subsets
and equality on X. Starting at zero, raise each coordinate as far
as possible up to θ while respecting the rank inequalities. Then
make a second pass raising each as far as possible with no cap
except the rank inequalities. All coordinates are multiples of 1/g.
A blocked coordinate lies in a tight set, which remains tight.
Tight sets are closed under unions and intersections by submodularity.
At termination their union is X, proving equality there.

After the first pass the total shortfall from θ is at most e_X.
Indeed take the union S of tight sets covering the clipped coordinates.
The shortfall equals θ|S|−r_X(S), at most e_X since

    r_X(S) ≥ min(a,|S|) − e_X.

The second pass adds at most 2e_X by |r_X(X)−a| ≤ e_X. Thus
Σ_{i in X}|z_i−θ| ≤ 3e_X. On a singleton use its local rank.

For τ ≤ θ ≤ 1−τ a tight subset S for z obeys

    τ min(|S|,g−|S|) ≤ min(a,|S|) − θ|S| ≤ 4e_X.                (5)

Every chain of tight sets therefore has O(1+e_X/τ) members, by
counting possible sizes near either end. Only this many coordinates
can change from θ. To see this for the first pass, each clipping
creates a tight set containing its coordinate. Take successive
unions. A later clipped coordinate might already be covered if it
gets zero. Handle this case as follows. All coordinates that end
below θ/2 number at most 6e_X/τ by total shortfall. Each remaining
clipped coordinate was raised by a positive amount, so could not
have belonged to the earlier union. These give strict increases.
In the second pass every positive increase likewise gives a new
tight set containing its coordinate, outside the earlier union.
All the sets used remain tight at termination. For e_X = 0 no
correction is needed at all.

For each label form a shift d_i as follows.

* In the central range τ ≤ θ ≤ 1−τ take z_i−θ.
* Below τ use max(0,z_i−3τ/2).
  Above 1−τ use min(0,z_i−(1−3τ/2)).
* On an exceptional singleton take z_i−θ.

Each nonzero on an extreme block costs at least τ/2 of absolute
change from θ, so there are O(h/τ) nonzeros overall. With τ of
polynomial denominator the shifts take only polynomially many
possible values.

### Decode the blocks from cuts

For every λ in [2τ,1−2τ] maximise over subsets S

    λ|S| + d(S) − r(S).

For Z = S ∩ X the corresponding local summand uses r_X(Z).
The sum of local summands upper bounds the global score by
diminishing returns. In the central range a summand is at most
(λ−θ)|Z|, attained at the better of the empty and full block.
At equality λ = θ its maximisers are exactly the z-tight subsets.
On a low extreme block all λ+d_i exceed z_i, making the full
block uniquely best. On a high extreme block all are smaller,
making the empty block uniquely best. Singletons obey the central
formula. The prefix before the tied fraction and the prefix
through it attain the sum of local maxima. So do all intermediate
whole-part prefixes.

The difference of the largest and smallest maximisers recovers
the entire tied group. Within it put two labels together when no
maximiser separates them. The resulting classes refine the hidden
parts since successive whole-part prefixes separate different parts.
Within a regular block there are at most O(1+e_X/τ) classes. Indeed
the traces of maximisers are tight there. A finite union- and
intersection-closed family containing the empty and full set has a
chain with as many strict steps as its number of inseparable classes.
Order the classes by forced implication of membership. Every ideal
is realised by taking unions of the smallest sets containing its
members. A linear extension now gives such a chain. Apply (5).
For e_X = 0 the only tight subsets are empty and full.

It is therefore enough to encode the sparse shift, name the exceptional
singletons to ignore, and merge classes inside defective middle blocks
by listing pairs of representative labels. This needs O(h/τ) named
objects since every positive e_X is an integer. All fractions queried
can be restricted to denominators ≤ n. This proves (4).

## 3. What the sample order constrains

Form the intersections of middle blocks X of P with middle blocks Y
of Q. Write c = |X ∩ Y|. For this ordered pair of families mark
any fixed min(c,|X|−c) labels of each intersection, using public IDs.
Let W(P,Q) be the union of these marks. It depends only on the two
unordered families.

Suppose a sample S occurs in the same relative part order in both
descriptions. More precisely, there is a listing of S with both
part indices nondecreasing. In each X, the touched intersections
are those meeting S. For every touched Y one may process X just
before or just after Y in the Q sweep. Let k_X be the largest
min(s,|X|−s) at these cuts, zero if none are touched. The maximising
cuts for distinct X can be executed together **with one proviso**.
When two successive X touch the same Y, an after cut could precede
a before cut. Run two sweeps instead, one maximising over before
cuts only and one over after cuts only. Each sequence is monotone
by sample agreement. Untouched parts can be inserted in the gaps.
Thus Σ k_X ≤ 6h/τ by (3), since each middle weight is at least 2τ.

In the Q order, the labels of X belonging to one touched Y occupy
a consecutive interval among the labels of X. Both endpoints of
the interval in cut coordinates are within k_X of an end. Intervals
lying wholly at either end have total length at most 2k_X. At most
one crosses the middle gap, and its complement has size at most
2k_X. If the end regions meet the bound is immediate. Hence

    |S ∩ W(P,Q)| ≤ 4 Σ k_X ≤ 24h/τ.                            (6)

If each description needs at most h sample deletions, discard both
exception sets first and add 2h to the bound. Apply also in reverse.

## 4. Choose one sample for all budgets

Use all integer budgets 1 ≤ h ≤ n and all dyadic τ from 1/8 down
through the first value ≤ 1/(8n). The minimum cost never exceeds n
by the all-singleton option. Write l = log₂(2n). There exists a
fixed sample S of size O(n/l) for which every ordered pair of
families above satisfies

    |S ∩ W| ≤ 26h/τ    implies    |W| ≤ C (h/τ) l².            (7)

Include labels independently at rate 1/l. For a larger W the
expected hit count μ exceeds C(h/τ)l. For large enough C the
probability of at most half the mean is at most exp(−μ/8).
For example apply Markov to 2 to the power minus the hit count,
whose mean is at most exp(−μ/2). By (4) and a union bound over
pairs and parameters the total failure probability is below 1/4.
The sample size exceeds four times its mean with probability at
most 1/4. Search for a working sample without any comparisons.
One can use integer ceilings for l throughout.

## 5. Recover the mask

Sort S. Pick a description Q minimising total block charge plus
the number of sample deletions needed for consistency. A true
witness P of cost h is feasible at cost at most h. Thus (6) and
(7) control W in both directions for these two descriptions.
In each description let the local answer take the cheapest a
labels in each regular block in the actual order and no singleton.

The local answer of P is within 2h bits of the optimum. Indeed
stable grouping in P order changes at most two bits per deletion
by the [inversion matching](../exchanges/INVERSION_MATCH.md), since
the undeleted subsequence is unchanged. The local defects charge
the remaining differences. Only Q's local answer must be computed,
by ordinary selection in linear total comparisons.

In a middle intersection of size c the two selections are nested
prefixes of the same list. The P prefix length differs from θ_X c
by at most min(c,|X|−c), using either the intersection itself or
its complement. Likewise on the Q side. The total discrepancy on
middle intersections is therefore at most

    |W(P,Q)| + |W(Q,P)| + Σ |p_i−q_i| = O((h/τ) l²).

Exceptional singletons cost at most 2h more. On the remaining
labels, if either fraction is below 2τ, then both are at most 4τ
apart from at most 3h/τ labels by Section 1. In blocks with fraction
at most 4τ at most 4τn labels per description are selected in total.
The high end is symmetric by counting omissions. Thus the error is

    O((h/τ) l² + τn).

Take τ within a factor two of √(h/n) l, using the trivial bound
when this exceeds 1/8. If the true regular fractions are bounded
away from both ends by δ, take τ between δ/8 and δ/4 instead.
Then a Q extreme can occur only on exceptional labels or where the
fraction difference is at least δ/2. This removes the τn term.
Neither choice is made by the algorithm. If δ is below 1/n the
claimed bound is trivial for h ≥ 1.

When h = 0, both costs are zero. The merge gives identical fractions
label by label. For mixed fractions the maximiser argument with zero
shift gives identical blocks, and pure fractions force all decisions.
Thus Q gives the exact answer in this case too.

## What this leaves open

The price of the sample is paid once for all block sizes and orders.
It still matters that the proposed fractions are monotone. The
pairing theorem is a special case. An arbitrary increasing sequence
of quota fractions is allowed, even if no two blocks have the same
size. This does not give a bound on h for arbitrary inputs. For
example an optimum on interleaved direct summands can be very easy
without its weight order giving short contiguous descriptions.

[Lean](../../LinearMatroid/FlagSample.lean) checks the scaled sweep
and merge inequalities, the tight-set size and chain bound, and
the disjoint interval accounting for all touched intersections.
The fractional basis construction, encoding, simultaneous sampling
and final algorithm are written proofs.
