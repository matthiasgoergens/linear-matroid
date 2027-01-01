# Reopen a row when its filtered answer fails a check

[Pooled thresholds](THRESHOLD_POOL.md) now reach linear comparisons for n rows at the full blocker scale without any incidence condition.

The [double sample](DOUBLE_SAMPLE.md) has two probabilities. Sampling
fewer rows makes the pilot cheaper. Sampling more keys makes the
filtered requests smaller. Doing both at once used to lose too many
answers. The way around this is to let a phase lose many answers,
**detect which rows to reopen**, then repeat on those rows alone.

Use the same n keys, m ≤ n matroid requests of bounded rank d,
hidden set H of size h and clean answers Gᵢ. Each key occurs at
most b times among the clean answers outside e exceptional rows.
Take b,d constant. Use the same repair price P as in the double
sample and write R = n/P + e + h.

**Result.** We can predict all answers with O(R) expected erroneous
rows and

    O((n + P(e+h)) (1 + log log(4P)))

expected comparisons. For m ≤ n/P^δ for **any fixed δ > 0** this
improves to O_δ(n + P(e+h)). The algorithm needs no information
about H or the exceptional rows. Earlier, the linear bound at
e+h = O(n/P) required δ ≥ 1/2 or restrictions on eligibility.

In particular take fundamental cocircuits of an arbitrary reference
basis, including each basis member. As in the [application](DOUBLE_SAMPLE.md#application-to-arbitrary-matroids),
assume H avoids the reference and the clean minima are distinct
outside e rows. Union the predictions and repair. This gives the
same comparison bounds for the **exact** minimum basis. Here m can
count only rows with repeated ordinary minima, after one batch of
ordinary queries. Removing the reference hypothesis remains open.

## Why a single check covers an adaptive phase

Sample rows at rate p and keys at rate s on the current universe.
For each row i the double sample keeps light keys for the union
of the sampled rows with i added. In a canonical colouring of that
union's sampled greedy basis let Iᵢ be the keys assigned to i.
Call a row exposed if Iᵢ meets H. As in the double sample, inserting
i ignores its own coin and the assignments for sampled rows are
disjoint. Thus

    E #exposed ≤ sh/p.

One unexposed row enjoys a simultaneous guarantee. Every omitted
key x is spanned by the strictly cheaper members of Iᵢ, by the
prefix augmentation argument. They are clean. Hence the strictly
cheaper clean greedy winners span x. In particular all clean winners
are kept. **For every later deletion preserving those winners**, the
filtered and unfiltered greedy answers coincide. Indeed omitted
keys still add zero rank at their turn, even when the filtered
greedy algorithm itself takes blockers. This last point matters
because the deletions will depend on the filter.

[Lean](../../LinearMatroid/Revalidate.lean) proves this implication
from the closure laws, clean prefix generation and the assignment
spanning property. The [binary regression](../../scripts/check_double_sample.py)
also checks the simultaneous guarantee by computing the envelope
of all possible winners and testing every later deletion preserving
the clean basis. It checks the sampling bound for rows whose filter
misses any member of that envelope.

## One phase

Keep a permanent set of removed keys and a ledger of confirmed
retirements. Initially both are empty. A row is damaged if exceptional
or if a clean winner has ever been removed. With f keys removed,
at most e+bf rows are damaged. For every undamaged row the clean
answer on the remaining universe is still Gᵢ.

Choose a scale A ≥ 16 with A⁸ < P. For the m₀ currently open rows
filter once, using

    p = A³/P,     s = 1/A³.

Run [collision sampling](COLLISION_LISTS.md) on the filtered rows,
with pilot rates starting at p and doubling up to Q = A⁵/P
(cap the last step at Q). Use the matroid-row variant of the
[collision proof](DOUBLE_SAMPLE.md#collision-sampling-for-matroid-rows).
Permanently remove each pilot answer. Count both earlier confirmed
lists and this phase's provisional retirements in every overload
test. A provisional retirement freezes the greedy answer obtained
in that round.

At phase end recompute each provisional retiree's greedy answer
**at its retirement time**, on all keys surviving then, ignoring
the filter. These are fixed row restrictions known from the history,
so [one batch](../batches/BATCH_BASES.md) suffices. Confirm precisely
the agreements. Reopen disagreements and all rows still active.
Drop their provisional entries. Keep confirmed lists forever.

Two facts justify the ledger. Confirmed lists have load at most 2b
because removing provisional lists only decreases counts. An
undamaged confirmed list is a true greedy answer at its retirement,
so every nonblocker in it belongs to Gᵢ. Thus at most 2bh undamaged
confirmed rows can be wrong over the entire run. Also an undamaged
unexposed provisional retiree always passes the check. No error
budget is spent merely because a filter was unreliable.

### Optional local check

We can even avoid the batch for revalidation. Recover Iᵢ from
the sampled union basis with i added. This basis is already known
from the common pilot and the residual answer on sampled keys
in the double sample. Choose the colouring by a fixed structural
rule. For a provisional answer B check, for every y in Iᵢ, that
the members of B no later than y span y. This costs at most d²
comparisons per retiree. Include even assigned keys removed by
later pilots in the test.

A pass implies agreement. For an omitted x the strictly earlier
members of Iᵢ span x, hence the strictly earlier members of B do
too. Conversely an undamaged unexposed row passes because its
clean winners survive in the filter and their prefixes span all
clean prefixes. The filtered greedy prefixes span these winners.
The test may reopen extra damaged or exposed rows, already in
the budget. This local variant is a written proof.

## Accounting

All variables below are expectations. Put D = e + b E f for f keys removed
before the phase. Write M for expected open rows, X for expected
exposed rows, F for expected new removals and U for expected new
blocker removals. Put D' = D + bF. Fresh coins conditional on the
history give X ≤ Ph/A⁶.

During this phase count the exposed rows as additional exceptions.
After pilot j, with expected uⱼ blocker removals at rate qⱼ, the
expected number still active is at most

    (2d+1)(D' + X) + uⱼ/qⱼ.

Indeed the overload proof counts damaged or exposed occurrences
even in frozen lists. In every other list nonblockers are clean
winners. The insertion charge for a wrong active row uses only
the current pilot. Using the running damage bound in place of D'
and unrolling as in [collision lists](COLLISION_LISTS.md#why-the-bound-does-not-grow-with-the-number-of-rounds)
gives

    F ≤ O(p M + Q(D+X) + U),
    M' ≤ O(D' + X + U/Q).

For the first inequality the initial pilot costs at most dpM.
Each subsequent pilot costs at most a constant times its rate
times running damage plus exposure, and at most 2d times the
preceding blocker removals in addition. The growth product is
bounded since the rates sum to at most 3Q. The second inequality
adds at most D'+X failed checks to the final active count.

Take A' = A^(5/4). With W = A⁴ M/P these bounds become

    D' ≤ D + O((W+D+h)/A + U),
    W' = A⁵ M'/P ≤ O(D'/A³ + h/A + U).

Here Q < 1/A³. In particular for an absolute constant c depending
only on b,d,

    D' + W' + h ≤ (1+c/A)(D+W+h) + cU.

For m > 0 choose the starting
scale directly as max(16,(n/m)^(1/4)), with no rounding required.
Then W = O(n/P). Rates may be simulated with free random bits.
The scales at least double, so Σ 1/A is bounded. Permanent deletion
gives Σ U ≤ h. Hence D+W+h = O(R) throughout.

For comparisons, the initial filter costs O(n + PpM + M/s).
Its shared pool has expected size at most dpM/s, and all private
lists together have expected size at most dM/s. Even scanning
everything in every round costs only

    O((1+log A) M/s) = O(PW)

since p ≤ 1 and (1+log A)/A is bounded. Add O(PF) for solving
pilots and O(n) for revalidation. This is O(PR) per phase.

When A⁸ ≥ P, expected remaining rows are at most O(√P R).
End with the original double sample on these rows **on the original
universe**, ignoring the ledger. Conditional on the history its
guarantee applies directly. This costs O(PR) and adds O(R) expected
errors. The earlier confirmed answers cost at most D+2bh expected
errors. The zero-row case needs no work.

The logarithm of A grows by a factor 5/4, giving O(1+log log(4P))
phases, or O_δ(1) when m ≤ n/P^δ. The remaining repeated linear
term comes from rebuilding filters on all keys even with the local check.
The probability and comparison accounting here are written proofs.

[Cached union pilots](CACHE_UNION.md) avoid the overhead for a linear number of rows with a small block cover.
