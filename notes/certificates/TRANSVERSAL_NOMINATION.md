# Finding many distinct minima behind unknown blockers

[Reserving both extremes](../batches/MIDDLE_PILOT.md) uses one shared row sample for two opposing assignments.

[Hidden blockers on coordinate lines](../adaptive-tests/AXIS_COVER.md) separate
adaptive suspension from choosing the suspension using one fixed
batch of extrema. On a binary family the costs are O(n) and
Θ(n log log n) comparisons respectively.

Suppose many sets would have different minima if only we could remove
a small, **unknown** set of labels. The same few labels might block
every set. Repeatedly finding and removing the current minima can take
arbitrarily many rounds. We can uncover many of the desired minima
with one auxiliary matching problem and one batch of set minima.

The matching problem uses only set membership. Even if the sets come
from unrelated bases of a nonrepresentable matroid, the construction
needs no simultaneous [projection of their hyperplanes](ROWS.md).

## A lemma for any set system

Fix m sets (rows) on the same strictly ordered labels. Write W(D) for
the distinct minima after removing D from every row. Ignore empty rows.
For any hidden set H write g = |W(H)|. Sample rows independently at
rate a in (0,1], obtaining S.

1. Let F be the greedy minimum basis of the **transversal matroid**
   whose independent sets are labels matchable to distinct rows of S
   containing them. Only the set F is required.
2. Return W(F) using **all** rows.

**Theorem.** The same algorithm, without knowing H or g, satisfies

    E |W(F)| ≥ g − E |F| − E |F ∩ H| / a
             ≥ g − am − |H| / a.

For example, let there be m rows each containing its own private
label and the same h cheaper blockers. With am much larger than h
but small relative to m, we lose little even as h grows. No fixed
number of rounds removing the current minima reaches a private
label in this example. The theorem allows arbitrary overlaps.

### Proof

Choose one witness row i for each distinct minimum xᵢ after removing
H. These g rows and their targets are fixed for the analysis. For a
sample T write F(T) for the matching answer. For every cheap prefix P,

    |F(T) ∩ P| = maximum number of labels of P matchable into T.

Indeed matchability is hereditary and augmentation follows by taking
an augmenting path in the union of two matchings of different sizes.
Greedy therefore fills every prefix to rank. In particular **one**
matching of F(T) restricted to each prefix realises all these maxima.

**Sampled misses.** If i belongs to T and xᵢ is absent from F(T), that
matching must assign i a label cheaper than xᵢ. Otherwise restrict
the matching to the strict predecessors of xᵢ and add xᵢ at the vacant
row i. This would increase rank at xᵢ. Every such cheaper label in i
belongs to H. Distinct missed sampled targets therefore cost distinct
members of F(T) ∩ H.

**Adding one row.** Suppose xᵢ is absent from F(S) but present in
F(S ∪ {i}). Then xᵢ is the minimum in row i outside F(S). Indeed,
if a cheaper y in that row were also missing from F(S), match the
strict predecessors of xᵢ using F(S) and add y at the new row. The
rank on that prefix has already gained one. It cannot gain another
unit at xᵢ since the old rank did not rise there and one extra row
increases the rank of any fixed set by at most one.

Thus every target outside W(F) either belongs to F, or is missing
even with its own row added. The latter event ignores that row's
sampling coin. Its probability is 1/a times the probability of a
sampled miss. Sum, use the distinct charges above, and apply |F| ≤ |S|.

## Consequence for arbitrary matroids

Here is a sufficient condition for Las Vegas expected linear comparisons.
Fix positive integers C,d, choose j ≥ 2000d, and set a = 1/(Cj²).
On any two supplied bases partitioning 2q labels, construct at most
Cq complements of flats with expected O(q) comparisons. Suppose there
exists a hidden H, possibly depending on the order and construction,
before the fresh sample, such that

    E |W(H)| ≥ q/d,                E |H| ≤ aq/(4d).

**This suffices for exact linear-comparison optimisation on all
matroids.** Even an unbounded number of blockers per row is allowed.
There is no known construction here meeting the hypothesis in general.

Apply the set-system algorithm. Each returned label wins in the
original matroid restricted away from F. Its cheaper remaining
competitors lie in a flat avoiding it. Restoring F displaces at most
|F| such winners, since all original winners outside F survive the
restriction and restriction cannot increase rank. With G the true
optimum and W = W(F), the [noisy prediction](NOISY.md) score satisfies

    E[|W| − 96|W − G|] ≥ q/d − 97q/j² − q/(4d) ≥ q/(2d).

This use of the auxiliary solution is important. We make no claim
that members of F are winners of the original problem.

### Paying for the matching answer

The transversal matroid may have 2q labels but its expected rank is
at most q/j². Use a fresh [sampling filter](../sampling/SAMPLE_CUT.md) at rate
1/j. Recursively solve the restriction to the filter sample, filter
using that answer, then recursively solve the surviving restriction.
The first call has expected size 2q/j. Conditional on the transversal
matroid the second has expected size at most j times its rank. Thus
the total expected size is at most 3q/j. These are ordinary exact
matroid calls. All matching and independence work is free. Filtering
and computing W(F) use expected O(q) comparisons by set extrema.

As in the [unequal release reduction](UNEQUAL_RELEASE.md), put
δ = 1/(2d). On an n-label instance the prediction pass has expected
sum of active sizes at most 4n/δ, with q at most the active size.
Include all auxiliary calls above and the exact repair calls. The
expected ratio of total child size to parent size is at most

    233/240 + 12/(jδ) < 1.

The recursive calls are charged even if an individual child is larger
than its parent. Generate the mathematical call tree with exact answers
and fresh coins first. Geometric decay of expected total size implies
almost sure finiteness and expected linear work in comparisons.

### Improved allowance for blockers

[Nested filtering](../projections/RELEASE_OVERLAP.md#paying-for-the-exact-projection)
improves the dependence on d. Let t be the least positive integer
with 2^t ≥ 1024d(t+1), set p = 2^(−t) and now take a = p/C.
The same result holds with the same hypotheses on g and H at this
new a. In particular, when the expected number of distinct targets
is at least a fraction ρ = 1/d of q, the allowed expected blocker
count aq/(4d) is of order

    ρ² q / (C log(2/ρ)).

Indeed minimality puts 2^t below 2048dt, and t = Θ(log(2d)).
The expected auxiliary rank is at most pq and 97p ≤ 1/(4d), so
the previous score proof still gives δ = 1/(2d). With t nested
half samples the expected total child size of this auxiliary solve
is at most 2(t+1)pq. The combined ratio is at most

    233/240 + 8(t+1)p/δ ≤ 233/240 + 1/64 < 1.

This improves the earlier cubic dependence on ρ. It uses only the
low-rank filtering calculation, with no overlap hypothesis.

## Verification

[TransversalNomination.lean](../../LinearMatroid/TransversalNomination.lean)
checks the two rank implications given the augmentation inequalities,
the exact sampling identity and expected coverage from the pointwise
counts, and score arithmetic. The matching arguments supplying those
inequalities, the application to flats and the recursion are written
proofs. [scripts/check_transversal_nomination.py](../../scripts/check_transversal_nomination.py)
checks all samples and hidden sets for 4,844 families on four labels
with up to four rows, up to row permutation. It also checks larger
random families and shared blockers. The exact averages use a = 1/4.
