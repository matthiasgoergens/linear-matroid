# Protect every short prefix without finding its members

Given n keys and n arbitrary sets, can we keep the first log P keys
of each set using only linear comparisons? Asking for the **exact**
sets can cost more. But we can retain a superset of every answer,
using only n times a small power of P incidences in total. There
are no supplied cutoff prices and no probability of losing a prefix.

There is a matroid version. Each request gets a short list that
still contains its greedy basis after **any** few deletions, chosen
even after seeing the output. Arbitrary additional contractions
are allowed. The lists simultaneously protect all these queries.
The bound on list size is in aggregate.

## Result

Let A ≥ 2 be a size parameter and T ≥ 1 fixed. Use n keys in a
strict cheap-first order, m ≤ n matroid rows Nᵢ of ranks dᵢ, and
positive integer budgets kᵢ. Assume

    Σ (dᵢ kᵢ)² = O(n log₂^T(2A)).

There is an algorithm costing expected O_T(n) comparisons producing
sets Cᵢ of expected total size O_T(n A). For every i, delete fewer
than kᵢ keys, then contract any further set. The greedy basis of
the resulting minor lies in Cᵢ. This is a guarantee on every run.
Perform the contractions in the original row before restricting to
the retained candidates. Some contracted elements need not be in Cᵢ.

For ordinary unit lists it suffices that **Σ kᵢ = O(n log₂^T(2A))**,
with no second moment bound. Then Cᵢ contains the kᵢ cheapest eligible
keys, or all eligible keys for a shorter row. Maxima follow by reversal.
A fixed power of a logarithm is allowed, with constants depending on
that power. The algorithm may do exponential unweighted work.

## Sample and compute the cutoffs

Let a = ⌈log₂(2A)⌉. Sample each key once with probability 1/a, using
the same sample S everywhere. Form Uᵢ by matroid union of kᵢ copies
of Nᵢ on the same ground set. Its rank is at most dᵢ kᵢ. Find the
**sorted** greedy bases Fᵢ of Uᵢ on S by [batched bases](BATCH_BASES.md).
With Q = Σ (dᵢ kᵢ)² and s = |S| the conditional expected cost is
O(s log₂(2+Q/s)), zero at s = 0. By concavity the expectation is

    O((n/a) log₂(2 + aQ/n)) = O_T(n).

For a unit row Uᵢ is just a quota kᵢ. Use [unordered batch selection](BATCH_SELECTION.md)
on S with Q replaced by Σ kᵢ and get the last selected keys by one
batch of maxima. No internal order is needed.

For each row keep the keys x that win in Uᵢ on S plus x. Call
these the light incidences. The sample contributes exactly Fᵢ.
An unsampled key outside the span of Fᵢ is automatically light.
Ignore loops. For every other unsampled key the test is one
comparison against the latest member of its fundamental support
in Fᵢ. Indeed the earlier sampled winners span the earlier sample,
and the support is the smallest subset of Fᵢ spanning x.
For a unit row the test is simply against the kth sampled key,
using infinity when there are too few. This sampled cutoff can
never come before the true kth key.

We need the incidences only up to a superset. A key's light flag
is decided by its strictly cheaper sampled predecessors before
seeing its own coin. Therefore

    E total light incidences = a E Σ |Fᵢ| ≤ a Σ dᵢ kᵢ = O(n a^(T+1)).

Guess every comparison in the tests is dark. Use the
[edge screen](EDGE_SCREEN.md) with exponent T+1 and its parameter
B₀ = A. More explicitly use the statement with internal parameter
max(2,⌊a/2⌋) and apply its affine cost and output estimates
conditionally on S. Averaging gives expected O_T(n) comparisons
and O_T(n A) retained incidences, since 2^(a/2) a^(T+1) = O_T(A).
Add the automatically light cases. The same estimate covers them.

**Keep multiplicities in the screen.** Different rows may test
the same pair. Use one edge per occurrence, even on the same
endpoints. The orientation code still works on this multigraph.
Actual indegrees with multiplicities determine an acyclic orientation
by the same balanced-difference proof. In an exact graph correction
call coalesce duplicates and choose any one of their guesses. A
wrong coalesced guess costs at least one wrong occurrence. Restore
every copy of the answer. Sampling and swapping positions in the
screen are performed on occurrences. Coalescing before the screen
and expanding all its false positives could lose the size bound.

## Why the lists survive deletions

Fix a key x omitted from Cᵢ. In Uᵢ take the greedy basis J of the
strictly cheaper sampled keys. It spans x. Colour J by the kᵢ
copies. **Each colour separately spans x in Nᵢ.** Otherwise that
colour could accept x, contradicting dependence of J plus x.

These are disjoint sets of cheaper keys. Fewer than kᵢ deletions
leave at least one colour untouched. Consequently x still loses
if present. Contraction only adds to the predecessors available
for the rank test, so cannot create a new winner outside the list.
Restricting a minor to a superset of its winners preserves its answer.

In fact an omitted x has kᵢ disjoint cheaper witnesses to its loss.
So it suffices for each desired winner that no such packing exists,
even if the total deletion count is much larger. One can also charge
only deletions among strictly cheaper nonloops in the row.

[Lean](../../LinearMatroid/SafePrefixes.lean) proves that one colour
survives and derives spanning from the failed augmentation test and
the row closure laws. The reductions to sampling and screening and
the cost analysis are written proofs. A [regression](../../scripts/check_safe_prefixes.py)
checks the threshold test and every allowed deletion and independent
contraction on 100 random five-element binary rows for budgets one
through three. Of 640,416 checks, 108,160 have a winner absent from
the original greedy basis.

## Collision sampling with no supplied cutoff

Take the [hidden deletion problem](../certificates/DOUBLE_SAMPLE.md)
on bounded-rank rows. H is an unknown set of h keys, and outside e
exceptional rows each key occurs in at most b clean answers, with
b fixed. Suppose each nonexceptional clean winner has fewer than
kᵢ strictly cheaper eligible blockers in its row. The weaker condition
excluding kᵢ disjoint cheaper spanning sets suffices as well. Allow
kᵢ up to any fixed power of log₂(2P), where P is the repair price.
In unit rows allow even arbitrary supplied kᵢ with their sum bounded
by n times a fixed power of log₂(2P).

Take A = max(2,P^(1/4)). The preceding construction keeps every
nonexceptional clean answer. Restriction therefore preserves those
answers after H is deleted. Apply [cached union pilots](../certificates/CACHE_UNION.md)
on the retained rows. The expected extra scan bill for I incidences
is O(E I log₂(2P)/√P) = O(n). Thus we get

    expected comparisons       O(n + P(h+e)),
    expected wrong rows        O(n/P + h + e).

In particular fundamental cocircuits with distinct clean minima
outside e exceptions and H avoiding the reference give the same
comparison bound for the **exact** minimum basis after
[repair](../certificates/DOUBLE_SAMPLE.md#application-to-arbitrary-matroids).
No bound is needed on how many clean alternatives beat the reference
member. Conversely [supplied cutoffs](EDGE_SCREEN.md#application-to-arbitrary-matroids-with-a-reference)
can handle arbitrarily many cheaper blockers if the clean prefix
through each cutoff is inexpensive in aggregate. The [pooled filter](../certificates/THRESHOLD_POOL.md)
now handles both difficulties simultaneously.
