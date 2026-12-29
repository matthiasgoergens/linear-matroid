# Deterministic bucket recovery with unknown deletions

One deterministic comparison tree can use all the following
promises at once, without knowing which labels to trust. This
strengthens [bucket advice](BUCKET_ADVICE.md) and the
[hidden subsequence theorem](../lower-bounds/HIDDEN_CHAIN.md).

## Guarantee

On n labels a proposal is an ordered list of disjoint sets of
size at most b, where b ≥ 1. We have a menu of at most 2^B
proposals. Use a strict weight order. Let S be **any** subset
of the labels in any one proposal on which its bucket indices
are nondecreasing in weight order. Write h = n − |S|.

For every integer k ≥ 1, in O(k(n+B)) deterministic comparisons
we obtain a named set U of omissions and a certified ordered
partition of the others into buckets of size at most b, with

    |S ∩ U| ≤ min(h/k, n/(k+1)),
    |U| ≤ (1+1/k) h.                                           (1)

These hold **simultaneously** for every such S on every completion
of the transcript. There is no input h. With b = 1 the output is
a single sorted subsequence. In particular a linear-bit menu of
candidate winner lists gives one certified chain missing at most
n/(k+1) members of every possible winner list represented there.

Two things make this work. Guess the actual ranks only of pivots,
as they arrive. Then retry the unplaced labels, making a correct
forecast *more* influential every time we fail to use it.

## Normalise the advice

Take zero-based ranks. The hidden record should give a blank off S
and the actual rank divided by b, rounded down, on S. There is
a menu of at most 2^(B+5n) such vectors covering all valid choices.

Guess the mask S and the set of its actual ranks in 2n bits. In
proposal order each nonempty surviving bucket receives its number
of consecutive entries of the sorted rank set. If its size is s
and there are g holes between its extreme ranks, it meets at most
2 + g/b grid buckets, rounded up. Tell each of its s labels which
one, using at most 2 + g/b bits per label (ceiling the logarithm
of the actual count). To see the bound, for g=0 one bit suffices,
and for g>0 use two bits plus floor(g/b), which can name at least
3 + floor(g/b) choices. Thus at most 2s+g bits suffice since s ≤ b.
The spans are disjoint. Pad unused bits and discard invalid words.
If the menu already gives partial actual grid addresses, skip this
step.

## Maintain an ordered grid

Maintain sorted pivots and the unordered **placed** labels in their
open gaps, initially all empty. A hit inserts one pending label
into its certified gap. When a gap reaches size 2b+1, select its
median and make it a permanent pivot, with b placed labels in
each new gap. This costs O(n) in total by linear selection, since
after the first split each gap contains at least b placed labels.
In particular consecutive pivots have at least b labels between
them in the full order. No two share a true grid address.

Start every record at mass 2^(−B−5n). At each new pivot branch
every record on its possible full rank between the previously
guessed bounding ranks. Reject guesses violating the required
spacing. Multiply mass by the corresponding prefix code weight.

Specifically if the old open rank span was r, the new spans x,y
sum to r−1. Use the [online split code](../prices/ONLINE_MERGE.md#the-coding-lemma)
on x,y. The total cost along the true branch is at most 8n bits.
For Φ(t) = 2 floor(log₂(t+1)), each cost is at most

    6 + Φ(x) + Φ(y) − Φ(r−1) ≤ 8 + Φ(x) + Φ(y) − Φ(r).

After p splits the remaining spans sum to n−p and Φ(t) ≤ 2t.
This proof allows arbitrary adaptive choices of the splitting
gaps. In particular even a pivot outside S gets an exact rank on
this branch. No rank query is made by the algorithm.

## Two weighted medians per attempt

For a pending label, records blank there abstain. Every other
record votes its mass for each gap allowed by its proposed address
and its guessed pivot ranks. This is one gap or two adjacent gaps
since at most one pivot shares the address. All votes concern
the same public list of gap indices.

Test a weighted median gap by comparing to its bounding pivots.
On a miss keep only votes strictly on the indicated side and
try once more. Stop early if no votes remain. On a hit place
the label and leave masses unchanged before any new pivot split.
On failure keep the label pending and update as follows.

* Leave all blank records unchanged.
* Double the mass of every nonblank record with at least one
  vote left, and discard other nonblank records.

With active mass W the initial votes weigh at most 2W. Two misses
leave at most W/2, also true if votes run out. Thus total mass
never increases. The true branch survives since on S the correct
gap is always among its votes. Each failed attempt on S earns it
one bit. Therefore at most B+13n such failures are possible over
the **entire run**. This counts repeated failures of the same
label even when pivots were inserted between attempts.

## When to stop

In one pass try every currently pending label once, in ID order.
Let D = B+14n. Stop when none remain or after the first complete
pass bringing the total attempts to at least (k+1)D. The overshoot
is at most n. Split each final gap once if needed to get size at
most b, leaving pivots as singletons. Comparisons within each
final bucket are unnecessary.

If there are still omissions after t passes, let A count attempts
and G attempts on S. There are at most n successes, so

    t |S ∩ U| ≤ G ≤ D,     (k+1)D ≤ A ≤ min(tn, G+th).

Hence kD ≤ th and (1) follows. The costs of rank branching and
enumerating all the proposals are uncharged structural work.
For a given transcript choose any completion and S only now.
The argument follows its surviving record on this very transcript.

## A deterministic reduction on arbitrary matroids

Fix b, and partition the hidden order into consecutive buckets
of size b except possibly the last. Write a = max(1,ceil(log₂ ceil(n/b)))
for n positive. In each bucket contract everything earlier and
restrict to that bucket. Let S consist of the labels in connected
components of these slices of size **at least a**. Then (1) applies
in O(kn) comparisons, without the buckets being known.

Indeed send the greedy basis, S and the unary degrees of a
spanning tree in each chosen component. At this basis the graph
induced in a bucket is exactly the fundamental graph of the slice.
Orient exchanges from winners to outsiders. Every edge goes weakly
forward in bucket order. Realise the given degrees by any forest
in the graph on S. The sum of head minus tail bucket indices is
fixed by the degrees and zero in the true forest. Thus every
realised edge stays inside its bucket and hence inside an original
component. The edge count forces exactly the original trees' vertex
sets. Send each recovered component's address in a bits, at most
n bits together. This gives the partial-address menu directly.
The same argument allows any union of components with at most n/a
components, chosen in hindsight.

The output applies to **all** these choices. On the retained labels
one may now answer local prefix queries on disjoint blocks without
sorting. For example for each output bucket independently choose
an increasing predicate, even using earlier replies. Locate its
transition in linear comparisons by median selection as in
[the prefix oracle](../pivots/PREFIX_ORACLE.md). Their total size
is at most n. Alternatively solve both extreme minors on each
bucket, contracting or deleting all omissions and contracting all
preceding retained buckets. The [boundary inclusion](../boundaries/BOUNDARY.md)
leaves at most 2|U| labels undecided altogether. Thus even the
deterministic exact solver reduces to two scans of size-b problems
and a residual of size at most 2(1+1/k)h.

This extraction alone need not shrink the problem. If the hidden
slices consist of tiny components then h can be n. In that case
[whole-cell closing](../general/CELL_CLOSING.md) instead gives many
noisy predictions from size-a problems. Turning these two outcomes
into an exact linear bound remains open.

## Checks

[Lean](../../LinearMatroid/BucketRetry.lean) verifies pivot spacing,
the mass inequality, witness credit and the retry bounds. The
[split code](../../LinearMatroid/OnlineMerge.lean) is checked separately.
The complete search and matroid reduction are written proofs.
[Finite tests](../../scripts/check_bucket_retry.py) check the search
on partial grid menus, including all 720 orders of six labels with
all erasure masks for two bucket sizes. They use true ranks to
simulate comparison outcomes and median selection.
