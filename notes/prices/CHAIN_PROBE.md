# A sorted subset buys membership predictions

[Posterior probes](../exchanges/POSTERIOR_ROWS.md) allow a large menu of rows when each record uses only a few.

[Ordered release tests](../projections/ORDERED_RELEASE.md) learn a different pool of competitors for each candidate and can reuse any subset in the next pass.

[Local peeling](../trees/LOCAL_PEEL.md) produces a sorted list for every
interval simultaneously. For exchanges only one endpoint needs
to be on the list. The other can lie anywhere in that interval.

**[Certifying a sorted subset](../entropy/CHAIN_SANDWICH.md).** With u unsorted
labels, 3Du comparisons leave at most u/D known exceptions on the
chain. One ordinary minor suffices. This improves the total size of
the random projection solves from 2q to at most (1+1/D)q for any
fixed positive integer D, independently of the training rate.

Suppose we somehow manage to sort a tenth of the ground set. It could
be an arbitrary mix of winners and losers, interspersed with labels we
know nothing about. How much does this help?

**Theorem.** Given any certified sorted subset C on an n-label matroid,
another bn deterministic comparisons, for any integer b ≥ 1, suffice
to predict membership in the minimum basis on C with at most 4n/b
wrong bits. In fact **any two completions** of the final transcript
disagree on at most that many bits of C.

The trick is to search for *one comparison per outside label*. We
don't need its slot in C. We don't even know which comparison we
want, since that depends on the answer to the optimisation problem.

[A limitation](../lower-bounds/MATCHING_ADVICE.md) applies if the possible opponents
in a row are unsorted. Even a menu of at most 2^n perfect matchings
can require Ω(n log* n) comparisons to predict most of the directions
in a matching named after the probes.

## The row lemma

A row consists of a target and a known sorted list of other labels.
Lists may overlap arbitrarily. Suppose each of L records forecasts
one position per row. A blank can always use position zero, a
sentinel cheaper than the target. On m rows we can spend bm
comparisons so that for **every** record at most

    (m + log₂ L) / b

rows leave its forecast comparison unresolved. Unresolved means two
completions disagree. The set of bad rows can depend on the record.

Start with one copy of each record. For each row sort the current
copies by their forecast positions. This sort compares only known
indices. Compare the target to the list entry forecast by the median
copy. If the entry is cheaper, all forecasts through the median are
settled. Continue on the right half. Otherwise continue on the left
half, dropping the median either way. Stop at depth b or on empty.

Keep all W original copies and add 2^b extra copies per surviving
copy. There are at most W/2^b survivors. Moreover if a forecast is
unresolved **all** copies of its record survived that row. A record
with d unresolved rows thus has at least 2^(bd) copies by the end,
while the total is at most L·2^m. This proves the lemma, including
ties between forecast positions. Only the probes cost comparisons.

## Which forecasts?

Fix the transcript before the probes. Use all bases as records, at
most 2^n. For a basis B call u,v partners when exchanging them
preserves basishood, with one in B and the other outside. When B
is the true optimum G every winner precedes all its partners.

For each row with target x, record B forecasts

* the **first** partner in the list if x belongs to B,
* the **last** partner if x lies outside B,
* a blank if there is no partner in the list.

Call a pair covered if either endpoint appears in a row for the
other, or its direction was already known. In a row resolved for G
the one forecast comparison settles every G-partner comparison in
that row by transitivity.

Take the actual order P and any completion Q. By the
[feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching),
the changed labels pair up into disjoint G-partners reversed by Q.
Each covered pair needs an unresolved row for G. Distinct pairs
charge distinct rows because they use distinct targets. Thus at most
(m+n)/b matched pairs are covered. **Every matching of reversed
G-partners** satisfies this bound, even if picked after the probes.

For the opening theorem give each label outside C a single row
listing C. All pairs touching C are covered. Take the optimum of
any completion as the prediction. The bound is actually
2(2n−|C|)/b, with no need for the algorithm to recognise its mistakes.

## A more flexible sufficient condition

The lists need not come from one chain. Even the labels on which we
hope to make progress can be hidden. On the actual order suppose
there is some set A of labels such that the uncovered G-partner
edges touching A have maximum matching size k. Then every completion
differs from the truth on A in at most

    e = 2k + 2(m+n)/b

bits. A and k can vary with the order and the preparation coins.

Here is a way to find useful predictions without being given A.
For any distribution on completions sample two independently.
The expected number of disagreements on the first one's A is at
most the mean e. Score a partial prediction by its number of
predicted bits minus 96 times its errors. At a label with minority
probability p predict the majority if p ≤ 1/96 and abstain otherwise.
This contributes max(0,1−96p) in expectation. Even conditioning on
the first order and its A, the probability of disagreement with the
second order is at least p. So the expected contribution dominates

    E[1{label in first A} (1 − 96·1{orders disagree here})].

Sum over labels. Apply finite minimax at the leaf to the score minus
|A| + 96e, allowing the adversary to choose both a completion and a
witness A. We obtain a random partial prediction guaranteeing
expected score at least |A|−96e on **each** completion for **every**
witness. This is a finite game with rational payoffs.
The posterior was only used to prove the value.

Consequently it suffices on every minor to prepare sorted rows
with expected O(n) comparisons, E m = O(n) and

    E max_A (|A| − 192 k(A)) ≥ δn

for some fixed δ > 0. Choose b a sufficiently large constant.
Flip a fair coin to keep just the winners or just the losers. This halves expected score.
Trim to an independent set in that polarity, removing at most the
number of mistakes, then use [noisy accumulation](../certificates/NOISY.md#accumulating-guesses).
This gives an exact expected linear comparison algorithm under the
stated preparation hypothesis. A useful special case takes A to be
all labels whose actual partner edges are covered, so k = 0.

The lists can be specified as unordered sets if the graph joining
all pairs within each list has cheap orientation. Apply
[graph learning](../entropy/STAR_ENTROPY.md) once to that union. Individual
lists can then be read in order without further comparisons.

## What a hard prior would have to hide

On the [record sequence](../rivals/HARD_SPLITS.md#choosing-a-single-hard-sequence)
with diverging rate R, take any preparation T of expected cost
o(Rn). Let S be **any** subsequence in true order, chosen even with
full knowledge of the input. If E|S| = Ω(n), then

    H(S | T) = Ω(Rn).

This holds even given the unordered identities of S and the entire
optimum as additional conditioning, since they cost at most 2n bits.

Indeed, otherwise along a subsequence [hidden chain search](../lower-bounds/HIDDEN_CHAIN.md)
recovers a certified C missing o(n) members of S at cost o(Rn).
Use its conditional distribution as advice weights, with
1 + H(S|T)/n ≪ b ≪ R and q = b. Probe C as above with the same b.
Predict the bits on C, force those decisions and leave the rest as
one minor. This is an approximate split with singleton problems for
all of C, each of rank zero or one according to its prediction.
The minor contracts predicted winners and deletes predicted losers.
Its answer changes on at most as many free labels as there were
wrong forced bits, by [the deletion and contraction argument](../lower-bounds/HIDDEN_CHAIN.md#why-this-matters-for-matroids).
Total expected error is o(n). The [potential calculation](../rivals/HARD_SPLITS.md#the-potential-calculation)
applies unchanged since preparation divided by R still costs o(n).
Singletons have zero comparison cost and potential at least one
each, contradicting vanishing total slack in the record bound.

So a counterexample must hide the order of **every linear-sized
subsequence**, even one selected with hindsight. This strengthens
the earlier condition on ordered winners or corrections. A random
permutation can hide a great deal of order, so this condition alone
does not settle the conjecture. The open step is to construct cheap
rows with sufficient exchange coverage, or exploit the structure of
instances where they fail.

## Verification

[ChainProbe.lean](../../LinearMatroid/ChainProbe.lean) verifies the median
probe tree, the copy budget along traces, the extremal position
implication and the distinct-row matching charge. The trace permits a different
reversing slot on each row, so it also counts the union of unresolved
forecasts. The matroid application uses the [Hall argument](../../LinearMatroid/ExchangePacking.lean).
The minimax and hard-prior deductions above are written proofs.
