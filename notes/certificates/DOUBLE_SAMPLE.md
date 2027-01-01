# Sample the keys as well as the rows

[Collision lists](COLLISION_LISTS.md) can charge the same key at
every scan even if only a few rows are still active. Here is a way
to charge the original key set once. It gives a linear comparison
bound at the full blocker scale for up to n/√P rows with **arbitrary
eligibility**. It also works when the rows are arbitrary matroids
of bounded rank.

## Result

Use n keys in a strict cheap-first order, m requests Nᵢ on those
keys with ranks dᵢ ≤ d. Ineligible keys are loops. For analysis only,
delete an unknown common set H of h keys. Write Gᵢ for the greedy
basis of Nᵢ after that deletion. Assume that outside e exceptional
rows every key appears in at most b of these answers. For example
the requests can ask for the first three eligible labels and each
label can occur in up to five of the desired triples.

Set J = 1+log* n, L = ⌈J log₂(2J)⌉, P = ⌈L(1+log₂ L)⌉. For fixed
b,d, we can predict the Gᵢ with

    expected erroneous rows    O(m/√P + h + e),
    expected comparisons       O(n + m√P + P(h+e)).

The algorithm knows neither the deletions nor the exceptions.
Errors here refer to whole answers. There is no promise that we
can recover an unspecified deletion exactly. Applications below
repair an independently defined matroid optimum.

In particular if m = O(n/√P) and h+e = O(n/P), expected linear
comparisons suffice for O(n/P) row errors. The direct approach of
[repeated scans](COLLISION_LISTS.md) could charge n log P even here.
At m proportional to n its O(n log(2P)) scan bound remains preferable.

## The filter

This part uses no load bound and permits any row ranks. Draw a
Bernoulli p sample A of the row indices and, independently, a
Bernoulli s sample S of the keys. For each set of rows T let U(T)
be their matroid union. Colouring an independent set means assigning
each of its labels to one constituent so each assigned set is
independent there. Use the abbreviations

    U = U(A),     Vᵢ = U(A ∪ {i}).

For a matroid M let light(M) consist of the keys x winning in M
on S ∪ {x}. Keep in row i exactly

    C ∪ Dᵢ,     C = light(U),     Dᵢ = light(Vᵢ) − C.

The same C is stored once. Adding a constituent preserves greedy
winners on every restriction. Indeed the union rank is the minimum
over T ⊆ X of |X−T| plus the sum of constituent ranks on T.
The additional term is increasing. For X ⊆ Y, take minimisers
for the old rank on X and the new rank on Y. Their union and
intersection are candidates for the old rank on Y and the new
rank on X respectively. Submodularity and monotonicity of the
additional term show that new minus old rank is increasing.
Consequently C ⊆ light(Vᵢ). The rank difference is at most dᵢ.

**Filter guarantees.** Write D = Σ dᵢ. Then

    E |C| ≤ pD/s,       E |Dᵢ| ≤ dᵢ/s,       E |Dᵢ|² ≤ (dᵢ²+dᵢ)/s²,
    E Σᵢ |Gᵢ − (C ∪ Dᵢ)| ≤ sh/p.                               (1)

For the size bounds fix A. A key's flag for C or Dᵢ depends only on
the strictly cheaper sampled keys, before seeing its own coin.
A sampled flag spends one unit of rank in U, or one unit of the
increasing rank difference for Dᵢ. Thus flag counts are bounded by
the waiting time for the corresponding budget of successes. Use
the negative binomial moments and E rank(U) ≤ pD. The rank
difference need not itself be a matroid.

For the loss bound fix S. For each T choose a canonical colouring
of the U(T) greedy basis on S. For i in T let Iᵢ(T) be the keys
assigned to i. If y in Gᵢ misses light(Vᵢ), the members of
Iᵢ(A ∪ {i}) strictly cheaper than y span it in Nᵢ. Otherwise take
the colouring restricted to the strict predecessors of y and
augment it with y in row i, contradicting the prefix rank test.
This works whether or not y was sampled.

Contract Iᵢ(A ∪ {i}) ∩ H in row i and delete the rest of H.
All missed y lose there by the spanning observation. Contracting
these blockers costs at most their number of clean winners. Indeed
the new winners are a subset of Gᵢ by diminishing returns and rank
falls by at most the number contracted. Thus the number of misses
at i is at most |Iᵢ(A ∪ {i}) ∩ H|. The latter ignores row i's coin.
Multiplying by p and summing gives at most E|S ∩ H| after averaging,
since the sampled rows use disjoint keys in one colouring. This
proves (1). It even counts repeated missing keys with multiplicity.

## Computing all the flags

First solve U on S, obtaining F. Use [repair from the empty mask](../repair/SAMPLE_POTENTIAL.md)
and the [general solver](../general/FUTURE_TREES.md), at expected
cost O(sn + PpD). Learn C by the usual [basis filter](../../THEORY.md#verification-and-sampling)
in expected O(n) comparisons, retaining the unspanned keys as well.

Set Z = S ∪ (E − C), where E is the common key universe. F spans
Z in U. In each Vᵢ restrict to Z and contract F. These auxiliary
matroids have rank at most dᵢ. Find their greedy answers on S − F
by [batched bases](../batches/BATCH_BASES.md) and apply the
[shared light filter](../batches/GROUP_REPORT.md#a-linear-filter-for-many-matroids)
on Z − F. For x outside C the U optimum on S ∪ {x} is F, so
the Vᵢ optimum there contains F. Contracting that subset of winners
preserves all other decisions. Hence the flags so obtained outside
C are exactly Dᵢ. No x in C − S is tested in the auxiliary
matroids. Including those keys in Z could invalidate the rank bound.
The total expected comparison cost for bounded d is

    O(n + Ppm + m/s).

Condition on the samples before using comparison routines with fresh
coins. The sample set in the shared filter can be supplied explicitly,
since its cost for fixed requests is linear in keys plus reports.
The same argument for unbounded ranks costs an additional
O(n log₂(2+Σ dᵢ²/n)), with D replacing m in the other terms.

## Collision sampling for matroid rows

Restrict each row to C ∪ Dᵢ. Count every row missing a clean winner
as an extra exception. All other clean answers persist. The following
extension of [collision sampling](COLLISION_LISTS.md) is useful even
without the filter.

Start each round with the remaining keys in active rows. Sample
active rows at the current rate q, solve their matroid union and
permanently remove its greedy basis F'. Compute the individual
greedy bases of all active rows on the survivors. As before retire
each row whose list touches no key of frequency exceeding 2b among
current and saved lists. Save its answer. Abstain on rows left at
the end.

The missing step is the charge for an undamaged row whose current
answer is wrong. Undamaged means nonexceptional with no clean
winner removed. At its first discrepancy the current row greedy
count on some prefix strictly exceeds the clean count there,
because the clean winners are still available. On that prefix
combine the sampled union winners with the row's current winners.
If the row was not sampled, these disjoint sets fit in the union
with the row added. Its canonical colouring must therefore assign
this row more than its clean count, including at least one blocker.
If it was sampled already, its canonical assignment must span every
key still available to that row at each prefix, or the union could
be augmented. Thus again the row receives more than its clean
count. In both cases receiving a blocker in the enlarged sample
is independent of the row's sampling coin. For the number Z' of
such wrong undamaged rows this gives

    q E Z' ≤ E |F' ∩ H|.

A wrong undamaged answer contains a blocker. Every nonblocker it
contains is a clean winner by restriction monotonicity. Thus the
retirement and overload proofs apply unchanged, even for rows whose
clean rank is below dᵢ.

## The scan bill

Take K = 2^⌈log₂ √P⌉, p = s = 1/K, and use rates 1/K, 2/K, …, 1/2
in the subsequent rounds. Handle K = 1 by a direct solve on each
row in one batch (there are no unknown-deletion guarantees needed
beyond O(m) errors in that case). Put R = m/K + h + e.
By (1) the expected initial exception count is O(e+h).
The [cumulative charge](COLLISION_LISTS.md#why-the-bound-does-not-grow-with-the-number-of-rounds)
with K replacing P as the inverse initial rate gives O(R) expected
pilot rank in total and O(R) expected final errors. Specifically
if mⱼ rows enter round j, the collision inequality gives

    E mⱼ ≤ O(R + Kh/2^(j−1)) ≤ O(KR/2^(j−1)).

This includes the first round by m ≤ KR. Each round costs expected
linear comparisons in incident keys plus row count plus P times
pilot rank. The key bound uses no independence of the survivors
and the filter. There are at most |C| shared keys per scan, costing
O(m log(2K)) in total. For the remaining keys use Cauchy–Schwarz
first inside the scan and then across its randomness,

    E Σ_{i active} |Dᵢ| ≤ √(E mⱼ · E Σ_i |Dᵢ|²)
                         ≤ O(K √(mKR) · 2^(-(j−1)/2)).

These costs sum to O(K²R) since m ≤ KR. The initial filter costs
O(n + Km). As K² = O(P), this proves the result.

## Application to arbitrary matroids

For a rank-m reference basis take one rank-one request per
fundamental cocircuit, including its basis member. Suppose H avoids
the basis and all but e clean minima are distinct. Each clean
minimum wins in the original matroid with H deleted. Their union
therefore misses at most e winners there and at most e+h in the
original. The returned union differs by at most twice the number
of row errors. Repair gives **exact** expected comparison cost
O(n + m√P + P(h+e)). In particular this reaches linear comparisons
with m = O(n/√P), h+e = O(n/P), even with no control of the
eligibility graph. We do not have such a reference in general.
The same repair works for a transversal assignment with a witness
using the desired lists, via [shortlist trimming](SWITCH_LISTS.md).

**Count only unresolved rows.** The reference rank may be n/2 or
larger. First learn every ordinary row minimum in one batch. Save
the rows with a unique nomination, leaving m rows whose nomination
is repeated. Among the saved rows at most h are wrong, since a
changed minimum belongs to H and these nominations are distinct.
Apply the theorem just to the remaining rows and use the same
repair. In particular, a reference with O(n/√P) colliding rows
and O(n/P) blockers and exceptions suffices, regardless of rank.
Without blockers this special case would already follow by taking
ordinary minima. The gain concerns the gap between n/P labels and
n/√P affected rows.

For arbitrary bounded-rank rows one can likewise retain every
ordinary answer touching only labels of frequency at most 2b in
the ordinary answers. Any wrong retained answer uses a blocker,
so at most 2bh are wrong. No hypothesis on the remaining incidence
patterns is needed for this preliminary pass.

[Lean](../../LinearMatroid/DoubleSample.lean) checks the adaptive
first and second moments at reciprocal integer rates, the row
sampling identity applied to a miss budget, and the prefix count
inequality. The matroid arguments and comparison analysis are
written proofs. A [regression](../../scripts/check_double_sample.py)
checks both samples, the residual contractions, moments, losses and
collision charge on 500 random binary families.

[Revalidation](REVALIDATE.md) reopens suspect rows and repeats with a smaller key sample, reaching n/P^δ rows for every fixed δ > 0.
