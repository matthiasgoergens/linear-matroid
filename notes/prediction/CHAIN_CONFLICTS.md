# A sorted sample forces disagreements outside it

[Fractional probes](FRACTIONAL_PROBES.md) allow ordinary exchange
errors of order n/log(2n) without expanding the list.

[Moving centres](MOVING_MENU.md) permit candidate corrections during
the comparison process, with a budget on improving paths.

[Unordered sample blocks](../boundaries/BLOCK_CONFLICTS.md) replace the sorting
factor log n by log(2+p) for deterministic menu prediction, where p
measures triangular exchange patterns between candidates. Local
matroid ranks account for unresolved comparisons.

Suppose someone gives us a list of L candidate minimum bases. Can
we narrow it to a small diameter **deterministically**, even against
an input chosen after seeing our algorithm?

**Theorem.** On any n-element matroid, O(n) deterministic weight
comparisons suffice to leave only candidates at pairwise Hamming
distance

    O(log(2L) log(2n)).

A listed optimum always survives. More generally with any integer
1 ≤ m ≤ n we can get diameter O((n/m) log(2L)) in
O(n + m log(2m)) comparisons. The initial sample can be fixed before
seeing any weights. Subsequent comparisons are adaptive. All
structural search is free.

Thus for log L = O(n/log(2n)) we can predict within any fixed
positive error fraction in deterministic linear comparisons, with
the comparison constant depending on the desired fraction and the
hidden constant. [Threshold lists](THRESHOLD_LIST.md) reached this
size for expected error on each fixed input. [Growing conflicts](GROWING_CONFLICTS.md)
gave a simultaneous deterministic guarantee for smaller menus by
sorting a sample alone.

## Two candidates give instructions for the same label

Sort a set S and number its members 1 through m, cheapest first.
Discard candidates with any exchange pointing backwards inside S.
An exchange for A points from a member y to a nonmember x if
A−y+x is a basis. It requires y cheaper than x for A to be optimal.

For each x outside S its slot is the number of sampled labels
cheaper than x. A candidate A allows an interval of slots.

* For a loser x, the lower bound is the index of its last sampled
  exchange partner, default zero. There is no upper constraint.
* For a winner x, the upper bound is one less than the index of
  its first sampled exchange partner, default m. There is no
  lower constraint.

These are just the constraints from exchanges touching S. We may
ignore interactions among the other labels.

**Conflict lemma.** For surviving A and B at least

    |S ∩ (A △ B)|

distinct labels outside S have disjoint slot intervals under A and B.
In fact each sampled member of A−B can be charged to a distinct
off-sample member of B−A for which A requires a strictly later
slot than B allows. The other direction is symmetric.

**Proof.** Construct a fictitious order giving B. Keep S sorted.
Place each off-sample winner of B immediately before its first
sampled exchange partner, or after the sample if there is none.
Put all off-sample losers last. Every B exchange points forward,
so greedy gives B. This construction may ignore any other comparisons
already made. We only use it to count conflicts.

Apply the [threshold witness lemma](THRESHOLD_LIST.md#the-thresholds)
to A on this order. For clarity, contract A outside S. Every sampled
member of A−B still loses, since its predecessor set has only grown.
The remaining rank is |S ∩ A|, so at least |S ∩ (A−B)| distinct
outsiders of A win. Each such x must precede a sampled A partner y.
Otherwise the contracted labels and cheaper sampled A partners
already span x by its fundamental circuit.

The witness x cannot lie in S since A passed its internal checks.
It cannot be an off-sample loser of B since those are last.
Therefore x belongs to B−A. Its first sampled B partner z exists
and is no later than y, because we placed x as late as possible.
Thus B requires x before z while A requires it after y. Interchanging
the bases gives disjoint witnesses on the other side. ∎

This proves a statement about two ordinary candidate answers.
Neither has to be reachable from the other in one independent batch.
For a tight example take disjoint rank-one pairs, sampling one
label per pair and choosing opposite winners in the two bases.

## Use the median vote

Keep any family of F > 0 unordered pairs of surviving candidates
we want to separate. Suppose each differs on at least t > 0 labels
of S. Write u = n−m. By the lemma some off-sample x has at least
tF/u conflicting pairs. If u = 0 such pairs are already impossible.

For this x ask each conflicting pair for one vote. Choose an index i
such that one candidate requires x before S[i] and the other after it.
Compare x with the sampled label at the median vote j.

* If x is cheaper, every vote i ≥ j loses the candidate requiring
  x after S[i].
* If x is dearer, every vote i ≤ j loses the opposite candidate.

Thus either answer destroys at least half these pairs. Discard all
candidates whose interval contradicts the reply. Even if an endpoint
is shared, each counted pair disappears. No comparison is repeated.

The new count is at most F exp(−t/(2u)). Iterating from F₀ pairs
until the count is below one takes at most

    1 + floor((2u/t) ln F₀)

comparisons when F₀ > 0. More generally the proof uses only the
**mean** sampled distance over current pairs. This is a quantitative
version of [far-pair halving](FAR_HALVING.md) after preparation.

## Choosing the sample

Set h = ln(2L), assuming L ≥ 1. Fix all pairs at full Hamming
distance at least 32nh/m. A uniform m-subset hits each difference
in mean μ ≥ 32h labels. The chance of fewer than 16h hits is at
most exp(−μ/8). For example, the mean product of m entries sampled
without replacement from d halves and n−d ones is at most
(1−d/(2n))^m by the elementary symmetric mean inequality. Markov
on two to the negative hit count gives the stated bound.

A union bound over at most L² pairs gives a single good sample.
Find it by enumeration using only the menu. After sorting this S,
apply the vote rule with t = 16h to the remaining designated pairs.
Since ln F₀ ≤ 2h this costs at most 1 + u/4 further comparisons.
There is no need to know which candidate is true. If the list empties,
report a miss. A nonempty list alone does not certify coverage.

Take m = min(n,ceil(Kn/log₂(2n))) to get linear cost for any fixed
K ≥ 1. If m = n the answer is exact by sorting. Otherwise increasing
K reduces the error bound proportionally.

## Exact recovery and the remaining problem

Put H = 1 + log* n and R = H log₂³(2H). Combining
[one-shot repair](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
with the [general solver](../general/FLOOD.md) gives expected O(n + kR)
comparisons for k erroneous bits. Hence log(2L) = O(n/(R log(2n)))
suffices for exact expected linear recovery on covered inputs.
Repair any surviving basis, using an arbitrary mask on an empty
list. Correctness is unconditional. The repair step uses randomness.

For unrestricted lists log L can be linear in n. The proof then
needs a linear-size sorted sample to guarantee a small error fraction.
The useful resource is more specific than the entire order. We need
many conflicting labels and a cheap way to route their votes to a
comparison that separates a large fraction of the pairs. The proof
does not supply that resource for general matroids.

## Checks

[Lean](../../LinearMatroid/ChainConflicts.lean) derives the directed
count from the rank witness lemma given the fundamental support
and latest-placement properties, adds the two directions, and
checks the median pruning inequality given sorted votes and the
surviving side. Constructing the fictitious order from exchange
data, the averaging and sample bounds, and the full comparison
algorithm remain written proofs.

[The checker](../../scripts/check_chain_conflicts.py) uses actual basis exchanges.
On 500 binary and uniform examples it checked 54,794 surviving pairs
and 478 adaptive queries, including preservation of the real optimum.

[Local endpoint comparisons](../batches/JUMP_HISTOGRAM.md#local-comparisons-for-a-menu)
implement the votes without sorting S when many partner sets share extrema.
