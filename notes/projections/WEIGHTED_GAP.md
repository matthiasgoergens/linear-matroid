# Hidden blocks with different forecasts on every label

[Intersecting sparse pilots](CYCLIC_PILOT.md) replaces the tail test by a first moment test. Chains of nearly tight cyclic flats also control the dense pilot without any uniform-prefix requirement.

[Local overload](LOCAL_OVERLOAD.md) gives sufficient rank conditions for both large-block sampling tests below.

Which parts of [two sampling rates](UNBOUNDED_UNIFORM.md) actually
need uniform matroids? The answer separates into two statistical tests
on large slices and an algorithmic test on small ones. This also
gives a concrete extension to **arbitrarily oscillating quotas** if
we have a public forecast that gets block totals approximately right.
The forecasts need never predict the individual winners.

## A concrete bound

Fix q ≥ 2 and a constant B. Give label i a public integer wᵢ in [0,q].
Take an ordered partition of the labels into hidden blocks X. Write
g = |X| and r_X for rank after contracting previous blocks and
restricting to X. As in [bounded blocks](BLOCK_ATOMS.md), allow
hidden nondecreasing integer levels λ_X with pᵢ = wᵢ + λ_X strictly
between 0 and q. Write p(A) for the sum over A. Use any mixture of

* blocks with proposed quota a in [0,g] and charge

      q e_X + |qa − p(X)|,    e_X = r_X(X)+a−2 min_{|A|=a, A ⊆ X} r_X(A),

* blocks of size at most B with zero charge if

      p(X) = q r_X(X),   p(A) < q r_X(A) for ∅ ⊊ A ⊊ X,           (1)

* exceptional singletons charged q, with any pᵢ in [0,q] consistent
  with the levels.

Charge q per deletion to make the order visit blocks in sequence.
Keep deleted labels in all ranks. Let h be the minimum total.
Use strict cheap-first weights with public tie breaks. Put
H = 1 + log* n and F = H ⌈log₂(2H)⌉².

**Theorem (written proof).** Given M, w, q and B, exact optimisation
takes expected O_{q,B}(n + F³⁰⁰ h) comparisons. The algorithm is
Las Vegas and may use exponential unweighted computation.

For example take λ identically zero and w the occurrence counts
in [twelve reference bases](../prediction/TWELVE_BASES.md).
On successive uniform slices with the true quotas the charge is
exactly the total variation of

    W(P) = 12 r(P) − w(P)

on the block prefixes P, plus the order deletion charge. This follows
by differencing consecutive values. The block averages of w can
rise and fall arbitrarily. A bound on the maximum of W alone does
not give the needed bound on variation for many blocks.

## A more general test

In place of the bounded blocks allow any size satisfying (1).
Use the following **local** experiment on each such block. Freeze
all but a Bernoulli sample at p in the q-copy union of its slice.
For every i compute the sign of the change from pᵢ when i too is
released. Use the actual internal order. Require the following
bounds with fixed constants, summed over the indicated blocks.

1. For g > F³, at rate 1/F the positive signs disagree with local
   greedy on O(n/F) labels in expectation.
2. For g > F⁷, at rate F⁻⁵ the expected number of labels belonging
   to zero-sign sets of size greater than F⁷/2 is O(n/F³⁰⁰).
   Count one zero-sign set per block.
3. For g ≤ F³, local greedy admits an exact decision tree of depth
   at most Cg, for a supplied constant C.

The theorem still holds with constants depending on the tests.
For fixed B sorting suffices for test 3, and the other tests are
vacuous once F³ ≥ B. A bounded initial range of F is covered by
the [general rate](../general/FUTURE_TREES.md). The large slices
need no local decision tree. Tests 1 and 2 concern a single internal
order, whereas (1) is purely structural.

## Finding the reservations

Choose a second description minimising structural charge alone,
ignoring deletions. For this search omit the three tests, retaining
(1). The two forecast vectors differ by O(h) in ℓ¹. Indeed merge by
level as in [bounded blocks](BLOCK_ATOMS.md#find-a-forecast-before-seeing-the-weights).
On a quota block with seen subset A the increment in q times rank
is at most

    q max(0,a−|A|) + q e_X ≤ p(X−A) + |qa−p(X)| + q e_X.

The first inequality uses the worst selection error, the second
uses p(A) ≤ q|A|. Blocks satisfying (1) need no surcharge. Thus
the sum of the smaller forecasts is at least q r(E)−2h and each
total is within h of q r(E). Choose a feasible sum f of q bases
nearest the second forecast. This gives ‖f−p‖₁ = O(h). Indeed (1)
is feasible locally by matroid union, and on a quota block adjust
the total to qa, distribute units cyclically among q colours and
repair each size-a set to a basis at cost at most e_X. Concatenate.

For any release S use the following ideal z. On (1) blocks use
the actual local release with reservations p. On quota blocks
keep p outside S and fill p(S ∩ X) units on the cheapest released
labels in X with capacity q each. On exceptions use the singleton
basis q times. The real counts c with f satisfy

    ‖c−z‖₁ = O(h)                                                 (2)

for every S, also in grouped order with arbitrary internal
permutations. The [rounded release proof](QUOTA_GRID.md#3-a-release-with-a-rounded-quota)
applies verbatim to the prefix of length p(S ∩ X). For (1) blocks
the ideal already is the local optimum, so no repair is needed.
The local tight traces concatenate in both cases.

The same two synchronised sweeps as in that proof lose O(h)
singly hit blocks. In detail z = p on such a block, and for a
proper nonempty seen subset A the increment bound saves one
unit. For (1) use strict slack on A. For quotas use

    q max(0,a−|A|) + 1 ≤ p(X−A) + max(0,qa−p(X)).

For multiply hit quota blocks use z(A) ≤ q|A| and z(X) = p(X)
in the ordinary increment bound. On (1) blocks z is feasible
with the right total. Thus all the step charges still apply.

## Why unequal reservations pass the sampling tests for quotas

Use the two pilots and sign decoding of
[two sampling rates](UNBOUNDED_UNIFORM.md#2-predict-the-effect-of-releasing-each-label-alone).
By inclusion conditioning (2) changes O(h/δ) signs in expectation
at rate δ, counting forecast mismatches too. For the ideal quota
experiment, if the other sampled labels have total mass m and j
of them precede i, the sign is that of m−qj.

For the dense sample S within X the positive signs on S are a
prefix whose length differs from p(S)/q by at most one. Only the
partly filled label can go either way. If A is the first a labels,
then

    p(S)/q − |S ∩ A| = Σ_{i ∈ S} (pᵢ/q − 1_{i ∈ A})

has mean δ(p(X)/q−a) and variance at most δg by independence.
Divide the expected sampled error by δ since each sign uses only
the other coins. For g > F³ this costs O(g/F + |p(X)−qa|).

For the sparse sample, the neutral unsampled labels occupy one
gap after j sampled labels with qj = p(S), if such j exists.
The gap depends on the identities sampled. Conditioning only on
sample size would not justify treating it as a fixed gap.

**Reinsertion lemma.** Let L be the number of unsampled labels
in that gap, zero if absent. For each integer t ≥ 1,

    𝔼 binom(L,t) ≤ ((1−δ)/δ)^t binom(2t,t).

Mark any t labels of the gap and add them to S, obtaining T.
The marks occupy zero-based positions j through j+t−1 in T.
The new floor quota floor(p(T)/q) lies between j and j+t.
Thus all marks belong to a window of at most 2t positions known
from T alone. Removing them recovers S, and its probability is
exactly ((1−δ)/δ)^t times that of T. Sum over T. This proves the
lemma without independence between the gap index and gap length.

With b = F⁷ and δ = F⁻⁵ take t = floor(δb/48). For sufficiently
large F, L ≥ b/3 implies binom(L,t) ≥ (b/(3t))^t. The probability
is at most (12t/(δb))^t = exp(−Ω(F²)). At most one sampled label
is neutral. This gives test 2 for ideal quotas even after charging
the whole block on failure.

## The decoder on nonuniform fragments

Use [the smaller-denominator parameters](QUOTA_GRID.md#5-smaller-denominators-and-the-cost-of-the-extra-copies)
in one cell with E = h and N = n + F³⁰⁰ h. For clarity, the
ingredients needed for that accounting are as follows.

* For g ≤ F⁴ a sparse hit has probability at most 1/F. With no
  hit every ideal sign is zero, also on (1) blocks because releasing
  one label forces its count. Charge a whole small block for a
  wrong sign, mismatch or deletion, at cost O(F⁹ h) in expectation.
* In the residual R of interior sparse zero signs the expected
  volume of fragments larger than b is O(n/F³⁰⁰ + F⁵ h), by test
  2 and the lemma. If an ideal fragment is at most b/2, charge
  twice its sign errors when the actual size exceeds b.
* On any further release inside R, a single hit leaves p unchanged
  in the ideal. Thus the forecast error is O(h + u + v) for u bad
  residual labels and v pairs released together in good fragments,
  with q fixed. Here bad fragments are oversized, exceptional or
  touch mismatches or order deletions. Their expected volume is
  O(N/F²⁹⁰). The singly hit sweep bound was proved above.

These are precisely the estimates for the 100 colourings with
F¹⁴ colours, the isolated marks and the last release in the linked
accounting. They give expected O(N) comparisons and O(N/F) labels
lost through excluded or failing groups. In applying simultaneous
damaging permutations use (2). Each fragment Y = R ∩ X has its
own ideal response independent of all the other fragments.

It remains to check what the local oracle recovers. On quota
fragments its bundled rank is min(q|A|,p(Y)) on A ⊆ Y, by putting
A first. On (1) fragments it is the rank on bundles after freezing
X−Y at p in the local union, by the same permutation argument.
In either case the total is p(Y), and every proper nonempty A
has rank strictly above p(A). For quotas this uses interiority.
For (1), pick i ∈ A and j ∈ Y−A. Moving one unit from j to i
in p is feasible by integral strict slack on every separating set,
preserves the frozen counts and witnesses the strict inequality.
Therefore the same tight atoms recover the fragments. Contracting
the smallest tight predecessor set recovers their ranks by
[diminishing returns](BLOCK_ATOMS.md), even without their order.

Override the dense predictions on recovered Y of size ≤ F³.
If the bundled rank is min(q|A|,p(Y)) throughout, select the
cheapest floor(p(Y)/q) labels, using f for p. Otherwise divide
the rank by q and use a depth-C|Y| decision tree found by free
enumeration. Use arbitrary predictions on malformed data or if
no such tree exists. All overrides together cost O(n). On an
intact (1) block the bundled rank is exactly q times local rank
by taking q copies of a local independent set and by the union
upper bound. The uniform branch therefore also works if triggered.
On intact quota blocks the rounding error is at most |qa−p(X)|.

For g ≤ F⁴ the small-block exceptions already cover incomplete
fragments. For g > F⁴ even a wrong override on the one recovered
short fragment changes at most g/F bits. Outside the overrides
use test 1 and the dense estimate wherever g > F³. The total
expected error is O(N/F), including actual order deletions and
quota defects. [Sparse repair](../repair/PRICE_ROUNDS.md) gives
the claimed exact bound.

[Lean](../../LinearMatroid/WeightedGap.lean) checks the sign,
reinsertion window, split saving and strict quota slack. The
counting argument, oracle reduction and algorithm are written
proofs. No general bound on the three tests or the minimum charge
is known here.

## Bounded prefix deficit can still cost linear variation

Here is a separation even after optimising the uniform partition.
Fix q = 12 and pᵢ = wᵢ = 6 throughout, with levels fixed at zero.
Take m disjoint copies of a six-label matroid. In each, allow at
most three labels overall and at most two of the first three.
Visit the copies consecutively in numerical order. There are two
complementary bases, for example {1,2,4} and {3,5,6} per copy.
Repeat each six times. Greedy in each copy reads

    1 1 0 1 0 0

so W on all prefixes repeats 6,12,6,12,6,0. Splitting each copy
in half gives exact uniform slices of ranks two and one. The
variation on these boundaries alone is 12m.

In fact **any** uniform-only description with these fixed forecasts
has charge Ω(m), even with order deletions. To see this, write its
predicted bits in grouped order, preserving internal order. They
differ from actual greedy by at most the sum of the e_X plus twice
the number of deletions, counting disagreements by label. Give
exceptional singletons their actual grouped greedy bit. Mark copies
with a deletion, a disagreement, or a deleted label reinserted
between their surviving labels. This marks O(h) copies. Among the
remaining copies there are at least m−1−O(h) consecutive pairs
still contiguous in grouped order, since an intervening insertion
can spoil at most one additional junction.

In the first copy of each such pair, positions 3 and 6 must both
end blocks. Each is a zero followed by a one, impossible inside
a cheapest-prefix mask. Positions 4 through 6 thus consist of
whole blocks. At least one has odd size, costing at least six
units of discrepancy or a singleton charge. These triples are
disjoint. Hence m ≤ O(h)+1.

Yet each entire copy satisfies (1). For a proper nonempty A the
rank is min(3, |A|, 2 + number of labels from the second half),
strictly greater than |A|/2. The mixed theorem has h = 0 with
B = 6. This example concerns fixed forecasts. It neither rules
out learning better forecasts nor shows hardness of optimisation.
It explains why looking for larger strict slices can help even
when every fine slice is already uniform.
