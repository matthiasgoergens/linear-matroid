# Sorting a small sample without sorting the rest

Suppose we can afford to sort p pivots. Which comparisons should we
make with the other items? Two different uses of the sample lead to
very different costs. All logs below are binary.

## The cost of asking for every gap

Pick p distinct labels independently of the weights. Even if someone
gives us their order, reporting the gap of **every** other label costs
at least

    (n−p) log((p+2)/2)

expected binary comparisons on some input. This includes random
samples, adaptive comparisons and reuse of comparisons within the
algorithm. The pivot labels themselves must be chosen independently
of the input order. Charge any preliminary comparisons too.

**Proof.** Give every label an independent continuous uniform weight
in [0,1]. Fix the random tape and condition on the pivot values.
If their p+1 gap lengths are qᵢ, the remaining labels have independent
gap indices of probabilities qᵢ. The average leaf depth of an exact
binary decision tree is at least the entropy of its output. Indeed,
the leaves form a prefix code, and aggregating leaves by answer can
only reduce entropy. Thus the conditional lower bound is
(n−p) times the mean of −log qᵢ for a fresh label falling in gap i.
The expected length of the gap containing that label is 2/(p+2).
A second independent label lands in it exactly when the two labels
are adjacent among the p+2 ranks. Jensen's inequality now gives the
claim. Average over the tape and choose an input at least as expensive
as the mean. Only strict orders matter, so a finite uniform distribution
on permutations gives the same comparison bound.

For p equal to roughly √n, n/log n or n/100 this is Ω(n log n).
This lower bound applies even to a *single* partition. It concerns
unrestricted input orders, without a staircase promise. It does not
apply to an algorithm that leaves most gaps unknown, chooses pivots
after looking at the weights, or checks an easy certificate first and
only partitions on failure. See also [the fresh-scan bounds](PIVOTS.md).

## A local alternative for closed two-ended trees

Let h count batches (including empty arrival lists), **not depth**.
A batch melds its children, adds labels, rejects minima and accepts
maxima. The final live set is empty. Fix an integer g ≥ 1 throughout.
There is a deterministic comparison bound

    O(n + (n/g + gh) log(n+1)).

This is a simplicity trade-off. The [general solver](DIRECT.md)
already gives linear comparisons for every tree. Here the only
recursive call is on the unclassified residue. We need no block
summaries of operation paths and no recursive solution of the sample.

**One pass.** With m remaining labels, stop and sort if m < 16gh.
Otherwise orient the problem so there are at least m/2 minimum pops.
Reversing priorities and swapping min and max exchanges the two answers.

Within each arrival batch form arbitrary blocks of up to 4g labels,
all full except possibly the last. In each block find the lowest g,
then the next g, and so on. The last group may be short. This takes
at most three linear selections per block. Leave each group unordered
and find just its minimum. Each such minimum y serves two purposes.

* It represents its own group in the sample.
* Its certificate is y together with the preceding group's nonminimum
  labels **in this block**. For the first group it is just y.

For example, with g = 3 and groups {1,3,2}, {6,4,5}, {8,7}, we sort
only representatives 1,4,7 in the sample. Rejection of 7 certifies
5,6,7. We never need to compare 5 or 6 with pivots in other blocks.

Sort all representatives once. Evaluate the sampled tree using their
ranks. At each batch with K full minimum pops and N full survivors,
reject F = floor(K/g) sample minima and keep C = ceil(N/g) sample
survivors by accepting the remaining maxima. Mark the certificates of
sample rejections. Prune those labels and cancel their minimum pops
by the [usual cancellation lemma](../../paper/sample.tex). Repeat.

**Safety.** At every threshold let q,p be the full and sampled live
prefix counts. Arrivals give q ≤ gp since each group supplies its
minimum, and meld adds inequalities. For total sizes Q,S, we have
gF + N ≤ Q ≤ gS, so F+C ≤ S. The update preserves the bound since

    min(N, (q−K)₊) ≤ g min(C, (p−F)₊).

While y survives, strictly fewer than C sampled items below y remain
after minimum pops. At most g(C−1) < N full items below y remain.
Consequently no still-live certificate member strictly below y is
accepted. The same count puts y within the N smallest if still live.
At the batch rejecting y, the sampled prefix through y has size at
most F. At most gF ≤ K full items lie in this prefix. Every certificate
member has therefore been rejected, possibly earlier. This argument
requires no relative order between blocks.

**Progress.** There are at most m/g+h representatives and m/(4g)+h
first groups. Rounding loses less than one minimum pop per batch, so
the sample rejects at least m/(2g)−h representatives. Each nonfirst
rejection certifies g labels, with disjoint certificates. We mark at
least m/4−2gh ≥ m/8 labels. The sum of the successive m is at most
8n, and h never increases. Each pass sorts at most 17m/(16g) pivots.
The final sort sees fewer than 16gh labels. This proves the bound.

| Fixed g | Approximate sample size in a pass | Sufficient for linear comparisons |
| --- | --- | --- |
| ceil(log(n+1)) | m/log(n+1) | h = O(n/log²(n+1)) |
| ceil(√n) | m/√n | h = O(√n/log(n+1)) |
| 100 | 1% of m | Solve sample recursively instead of sorting, with a suitable base case |

For the last row the combined child population is at most
(7/8 + 17/1600)m. With direct sorting below 1600h, **each** terminal
problem costs O(size log(h+1)), so this variant immediately gives
linearity for bounded h. Use `Local(weights).solve(t, 100, recurse=True)`
for this version.

## A better schedule when the batch count is known

The default implementation adapts g as m decreases. Sort the residue
once m < 16h. Otherwise use g = floor(m/(16h)). The same pass still
marks at least m/8 items. Since g ≥ 1,

    m < 16(g+1)h ≤ 32gh,

so the sample has fewer than 33h items. A constant number of pivots
per batch **on average** suffices, even when the batch sizes differ
arbitrarily. We sort at most O(h log(2+n/h)) representatives in total,
counting repetitions. The comparison bound is

    O(n + h log(h+1) log(2+n/h)).

In particular this is linear for h = O(n/(log n log log n)).
To see it directly, put x = n/h and L = log(h+1). When x ≥ L²,
L log(2+x) = O(x) since log(2+x) = O(√x). Otherwise log(2+x)
is O(log(2+L)). Thus the bound is also

    O(n + h log(h+1) log(2+log(h+1))).

The thin-batch staircase has h proportional to n and falls straight
into the final sort. [Iterated sampling](DESCENT.md) handles arbitrary
trees using exact block summaries. The same note gives an alternative
that removes pop rounding but can leave too many distinct representatives.

## Evidence

[LocalPivots.lean](../../LinearMatroid/LocalPivots.lean) checks variable-scale
rounding, legality, threshold preservation, protection through a pop,
the volume implication given the counting hypotheses and the 33h bound. The entropy
argument, group construction, tree induction and overall recurrence
above are written proofs. [scripts/local_pivots.py](../../scripts/local_pivots.py) implements
the deterministic sorted-sample algorithm and counts weight comparisons.
The structural work, including evaluation by integer ranks, is free here.
Run `python3 -B scripts/check_local_pivots.py` to check mixed orientations,
ties, short groups and branching against exact evaluation.
