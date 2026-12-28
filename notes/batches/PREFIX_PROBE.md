# Searching unsorted lists for useful exchange comparisons

**Update.** [Descending probes](RARE_PROBE.md) reduce the arbitrary
list bound to O(n (1+log* n)) when m = Θ(n), with a sharper bound
for smaller menus and fewer lists.

Suppose the neighbours worth checking for each element tend to come
early in a list we can write down from the matroid. The list order
need have **no connection with weight order**. How can we stop at the
right place without knowing the optimum?

A row gives a target x, a list of distinct other labels, and a desired
direction. For example we want the listed labels cheaper than x.
Call entries on the wrong side blockers. Fix an integer d ≥ 0.
A prefix is safe if it has at most d blockers. A certified prefix
reports all its blockers and establishes the directions of **all**
its entries by comparison.

There are n labels, m = O(n) rows and L = exp(O(n)) public records.
Each record forecasts one prefix length per row, possibly zero.

**Prefix theorem.** For fixed d and ε > 0 we can return a certified
safe prefix per row. On every fixed strict input, for each record,
the expected number of rows where its forecast is safe but our
prefix is shorter is at most εn. We need no promise on its other
forecasts. Expected comparison costs are

* O(n) for lists each assembled from a bounded number of forward or
  reversed intervals of public sequences of total length O(n),
* O(n s log(2+s)) for completely arbitrary lists, where s = 1 + log* n
  with the iterated logarithm stopping at 1.

The first algorithm is deterministic. Both allow the rows and records
to be chosen after an earlier transcript, using fresh randomness.
As usual only weight comparisons are charged.

## Application to arbitrary matroids

Minimise and use all bases as records. For each basis B we can decide
which of its exchange pairs to assign to which rows. Assign only to
a row for one endpoint containing the other, in the direction required
by optimality of B. A winner wants dearer partners and a loser wants
cheaper ones. For each row forecast the last assigned position, or
zero if empty. All assignments are made **before** the prefix search.

For the true optimum G count a pair as covered if its direction is
already known or it is assigned to a row whose forecast is safe.
This allows an arbitrary number of blockers *after* the forecast.
An early partner in a row with an unsafe forecast gets no automatic
guarantee. More generally we can offer exp(O(n)) assignment plans
per basis and analyse the best one for the actual order.

For any subset A let k be the maximum matching size of the uncovered
G-exchanges touching A. As in [sorted rows](../prices/CHAIN_PROBE.md), any
completion of the output comparisons disagrees with G on at most

    2k + 2f labels of A,

where f counts the safe forecasts missed for the actual record.
Indeed the [inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
pairs up changed labels. Each covered pair in it requires a distinct
missed row, since the matching cannot repeat a target. In particular
with k = 0 on the whole ground we get at most 2εn expected wrong bits.

With A unknown the same [leaf minimax argument](../prices/CHAIN_PROBE.md#a-more-flexible-sufficient-condition)
gives expected score at least |A| − 192k − 192εn. It applies to
every completion and choice of witness, using the actual f in the
leaf game before averaging. Thus it suffices on every minor to
obtain E max (|A| − 192k) ≥ δn for some constant δ > 0, maximising
over A and the offered plans. Use ε < δ/384. [Noisy accumulation](../certificates/NOISY.md)
and exact repair retain the stated asymptotic cost since the extra
factor is nondecreasing in n. We have **no general construction**
of such lists. The second bound is conditional too.

## Shared sequences

Build the max Cartesian tree of each sequence by a monotone stack.
Each occurrence pushes once and pops at most once. Thus O(n)
comparisons suffice. The maximum in every interval is now known
from its endpoints' lowest common ancestor, since inorder traversal
gives sequence order and parents dominate descendants. Also build
min trees for the opposite direction.

A queried prefix splits into constantly many intervals. Take the
greatest of their maxima, remove its position by splitting its interval
and repeat up to d+1 times. Comparing the resulting keys with the
target gives the safety bit and, on success, all blockers. The
comparison cost is constant. For example each target may have its
own starting point and direction on a common circle.

Safety is monotone in prefix length. Use the [median record search](../prices/CHAIN_PROBE.md#the-row-lemma)
on this bit. Return the greatest tested safe length, initially zero.
A safe forecast longer than that survived every probe, since no
unsuccessful test can discard it. Taking constant depth b with
(m + log₂ L)/b ≤ εn proves the first bound.

## Arbitrary lists

One adaptive prefix query can involve every key. Instead of paying
for it separately, build a small set of representatives for each row
in parallel. Those sets need only reproduce the safety bit at the
current sample density. We verify on the full ground at the end.

Let D₀ = 1 and Dᵢ₊₁ = 2^Dᵢ. Use independent samples Sᵢ of all
labels at rates 1/Dᵢ, ending at the first h with Dₕ ≥ log₂ n
(take h = 0 for n ≤ 2). Always compare against the original target.
Keep **original** position indices and ignore entries outside the
sample. Work down from h to 0. Start each row with a cap equal to
its length. At every stage use median record search restricted to
the cap, clipping forecasts to the cap, then shrink the cap to the
largest length tested safe, or zero. A truly safe forecast inside
the cap stays safe on any subset of entries.

Sort Sₕ outright in expected O(n) comparisons. Its sorted order
allows any sampled prefix safety test with at most one comparison,
using the (d+1)st largest entry or automatically passing for fewer.
Reverse the order for rows wanting dearer labels.

### Moving to a denser sample

At stage i < h hash the entries of each capped row in Sᵢ independently
into Kᵢ buckets, with fresh coins, where

    Kᵢ = ceil(C · 2^i · Dᵢ₊₁).

Keep only the largest weight in each nonempty bucket, reversing as
needed. If each of the first d+1 blockers in list order (or all
if fewer) is alone among blockers in its bucket, it survives. Thus
**every** prefix safety bit inside the cap is correct simultaneously.
No independence from the subsequent adaptive probes is needed.

Consider the first stage at which this isolation condition fails
for a particular row. Until then its old cap was safe on Sᵢ₊₁.
In the fixed list of all blockers, the cap therefore ends before
the (d+1)st hit of Sᵢ₊₁, or the list runs out. The expected number
of blockers up to and including that hit, truncated at the list end,
is at most (d+1)Dᵢ₊₁ by geometric waiting times. This bound is
**unconditional**. Multiply the capped count by the indicator of
no earlier failure before bounding it by that waiting time. This
avoids conditioning the sample on how the cap was found.

With v sampled blockers in the cap the conditional collision bound
is (d+1)v/Kᵢ by union bound over the required blockers and their
possible colliders. Consequently the probability of first failure
here is at most (d+1)²/(C 2^i). Choose C large enough that at most
εn/2 rows fail in expectation after summing over stages and rows.

### Preparing every probe before asking any

Use [batched set maxima](../../THEORY.md#verification-and-sampling) on
all buckets together. For each row there are now at most Kᵢ+1
distinct representative prefixes. Compute their (d+1)st extrema
by d+1 more batches, removing previous extrema. The probes need
only compare those labels to the targets.

Each batch on u sampled keys costs O(u log₂(2+m Kᵢ/u)) expected
comparisons, zero for u = 0. By concavity the expectation is

    O((n/Dᵢ) log₂(2 + O(Dᵢ Kᵢ))) = O(n),

since log₂ Dᵢ₊₁ = Dᵢ and i = O(Dᵢ). After the final stage use
d+1 full extrema batches on the m final prefixes to certify them,
replacing any unsafe one by the empty prefix. Only rows with a
hash failure can require replacement.

### Sharing one budget over all stages

Let t = h+1, c = ceil(log₂ t) and choose a positive constant a with

    (log₂ L + 2m)/a ≤ εn/2.

Carry the same copies of the records across all stages. At each
row use depth a+c and add 2^a extra copies per surviving copy.
The multiplier for total mass is at most 1+2^(−c) per row visit,
so final mass is at most L exp(m). Each time a safe forecast is
first lost by cap shrinkage, all its copies survived the search.
Therefore for each record at most (log₂ L + 2m)/a such losses
occur. This count is pathwise, even when the representatives are
imperfect, since taking a subset never creates blockers. Add the
hash failures for the expected guarantee. The probes themselves
cost O(mt(a+c)), giving the claimed bound.

The remaining overhead comes from revisiting the targets at every
density. The number of labels used in each maxima batch shrinks,
but each row still has its own target.

## Proof scope

[PrefixProbe.lean](../../LinearMatroid/PrefixProbe.lean) checks isolation,
prefix safety with exceptions, the first-loss implication, truncation
at an old sample hit for d = 0 and the mass step. It uses the
[median probe argument](../../LinearMatroid/ChainProbe.lean). The random
sampling estimates, scheduling, Cartesian tree implementation and
matroid consequences above are mathematical proofs.

[The executable audit](../../scripts/check_prefix_probe.py) checks the caps,
individual record losses, mass growth and final verification. It
deliberately tries small bucket counts to exercise collision failures.
Direct scans stand in for the batched extrema algorithm, so this
checks the invariants and makes no comparison-cost measurement.
