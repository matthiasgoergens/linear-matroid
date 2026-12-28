# All cross-only solves for the price of sorting by average displacement

[Sparse interpolation](SPARSE_HISTORY.md) improves the charge to a
sum of individual logarithms and also handles ordinary histories.

Fix **any** basis B and **any** layout of n ≥ 1 labels. Call members
of B rows and the other labels outsiders. Prices have one unknown
strict order. At gap i let Aᵢ be the first i labels. Contract rows
outside Aᵢ, delete outsiders inside Aᵢ and find the cheapest free
basis Fᵢ. Put

    Tᵢ = (Aᵢ − B) ∪ Fᵢ,     wᵢ = |Tᵢ − Aᵢ|,     W = Σᵢ wᵢ.

**Theorem.** All n+1 answers can be recovered in expected

    O(n log₂(2 + W/n))

comparisons on each fixed input, without knowing W. This is tight
as a worst-family bound. In particular W = O(n) suffices for
linear comparisons even if a few gaps have very large widths.
Output costs and all other unweighted work are free.

For a layout basis this is precisely the W of [release area](RELEASE_AREA.md).
In general run again on the reversed layout to obtain the opposite
cross-only solves. The two areas add to the sum of the
[release ranges](RELEASE_RANGE.md). If all rows come first, the
gap just after them gives the ordinary optimal basis. That choice
can make W quadratic and the theorem then only gives sorting cost.

## One hidden permutation

The sets Tᵢ are nested. A deleted outsider stays included. A free
winner stays included too, since the contracted set shrinks and
the permitted ground shrinks, so the greedy predecessor set only
shrinks. If the winner itself is deleted we explicitly include it.
There are exactly |Aᵢ ∩ B| free places, so |Tᵢ| = i. Thus Tᵢ are
the prefixes of a permutation. The sum of absolute displacements
between this permutation and the layout is 2W, by counting both
directions across each gap. In particular w changes by at most one
per step and is zero at both ends.

If T at two gaps l,r is known, all intermediate solves need only
the order on Tᵣ − Tₗ. At each intermediate gap keep the prescribed
contractions and deletions, contract free members of Tₗ and delete
free labels outside Tᵣ. These fixings agree with the true optimum,
so greedy on the remaining labels suffices. There are at most r−l
of them across the whole interval. No pricing of the fixed sets
is needed.

## Estimate the spacing by solving a smaller instance

1. Sample each label independently with probability 1/2. Contract
   unsampled rows and delete unsampled outsiders. Recursively solve
   the entire sweep on the sampled layout and its remaining rows.
   At each original gap read the sampled width sᵢ at the corresponding
   compressed gap, using the same answer on repeats.
2. Start at gap zero. From each visited i < n jump to
   min(n, i+1+sᵢ). Find the exact answers at all visited gaps by
   **one** [batch correction](../batches/BATCH_CORRECTION.md) call with fresh
   coins. In each free problem guess its free rows, a basis with
   exactly wᵢ missed winners.
3. Sort each intervening difference and fill in as above.

Stop at zero or one label. A full sample can be redrawn before
recursing, since it would only repeat the same problem. The analysis
allows such dummy calls. The only recursive sweep is step 1.

## Why the random choice of gaps is safe

At a fixed gap, sampling amounts to freezing a subset of free labels
to their reference bits. Hence sᵢ ≤ wᵢ. Also sᵢ dominates a
binomial Zᵢ with wᵢ trials of probability 1/4. Indeed every sampled
losing row still loses after contracting the other rows. There
are at least that many winning outsiders. Mark that many of them
before exposing outsider coins. Each retained mark still wins
after deleting the other outsiders. This is the count version of
[profile thinning](../exchanges/PROFILE_BUDGET.md#independent-thinning-inside-the-sample).

Let J be the visited gaps except n. The sampled widths are also
1-Lipschitz in original positions. From i through i+sᵢ they are
at least sᵢ,sᵢ−1,…,0. These intervals are disjoint and fit through
gap n since sᵢ ≤ n−i. Thus

    Σ_{i in J} (1+sᵢ)² ≤ 2(n+1+W).

This already pays for sorting the differences, by concavity of log
with weights equal to their sizes summing to n. For the batch
correction bill we need the **true** squared widths. Pointwise,

    wᵢ² ≤ 32(1+sᵢ)² + 2 max(0,wᵢ−4Zᵢ)².

Charge the second term on **all** gaps, even unvisited ones. Its
expectation is at most twice the variance of 4Zᵢ, namely 6wᵢ.
This avoids any conditioning on whether a gap was selected. Thus
E Σ_{i in J} wᵢ² = O(n+W), and Jensen gives the claimed rate for
the batch at this call.

Finally the compressed area counts only gaps just after sampled
labels, with each contribution bounded by the original w there.
Expected compressed area and expected size are therefore at most
half their parent values. At depth j the expected bill is at most
a constant times

    2^(−j) n log₂(2 + W/n)

by joint concavity and monotonicity of the perspective
m log₂(2+a/m), with zero bill on empty calls. Sum over j.

## Tightness and scope

Use independent uniform matroids of rank m on 2m labels, laid out
block by block, rows before outsiders in each block. All outsiders
are cheaper than all rows. While passing the rows, the free optimum
in that block takes the cheapest one, two, …, m outsiders. Answering
all gaps sorts those m keys. Widths rise from zero to m then fall
to zero, giving area m² per block. Independent random permutations
within blocks force Ω(n log m) expected comparisons for m ≥ 2 by
the decision-tree leaf count. For constant width, independent
two-label rank-one problems with unknown winners give Ω(n).

The obstruction is specific to requesting the whole sweep. The
single optimum in the sorting example needs no internal outsider
order. For general optimisation a useful next question is how to
request only selected positions of the hidden permutation while
preserving the savings from shared sampling.

[Lean](../../LinearMatroid/GapSweep.lean) proves nesting from rank
diminishing returns, the triangular spacing bound and the pointwise
squared-error inequality. The probability and algorithm analysis
above are written proofs. The [reference test](../../scripts/check_gap_sweep.py)
uses direct scans for the batch oracle and checks the reconstructed
sweep, sampled widths, spacing and displacement identity.
