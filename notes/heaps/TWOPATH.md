# Batching a double-ended meld tree

A batch melds disjoint child outputs, inserts a set of labels, rejects a
specified number of minima, and accepts a specified number of maxima.
The remaining labels are live. Counts are independent of the weights.
We use distinct keys, breaking ties by label. Pop requests are assumed
successful, since empty requests can be eliminated using sizes alone.
A min run and a max run with sufficient input may be interleaved in any
order without changing the three output sets.

**Lean theorem.** For any positive integer B and n > B,
[TwoHeap.batch_bags](../../LinearMatroid/TwoBatch.lean) produces a batched
tree with the same labels and the same rejected, accepted and live bags.
The worst-case comparison budget is Bn. For h output batches it proves

    B(h + 6) ≤ 18n.

This implies the earlier bound h ≤ 22n/B. A batch counts once regardless
of its pop counts. Binary melds alone cost no batches.

For the path itself, start with
[TwoHeap.path_bags](../../LinearMatroid/TwoPathBags.lean). The important
quantifier order is that one summary is chosen **before** the incoming
bag. It works for every bag of the given size and every priority assignment
agreeing on the order of local labels. Priorities may tie. The label order
breaks ties. The companion theorem `path_summary` permits any incoming
tree, including prior rejections and acceptances. The conclusions use
permutation equality separately for each of the three bags.

## Two extreme runs suffice

[TwoEndpoints.interpolation](../../LinearMatroid/TwoEndpoints.lean) proves
the reconstruction formula below. [Two.PathProof.response](../../LinearMatroid/TwoPath.lean)
instantiates it with the actual operations.

Consider a path with an incoming bag Q of known size s. Along the path,
local items arrive at specified positions, and minimum and maximum pops
occur. Already decided labels from side subtrees are kept separate.
Run the path twice with s dummy incoming items, first all above every
real key (the **high run**), then all below every real key (the **low
run**). Keep the final status of every local label and the number of
dummy items in each of the three statuses in each run.

**Why these data determine the entire response.** Fix a threshold t and
call keys at most t cheap. Let q be the initial number of cheap items
in Q. Consider the cumulative cheap rejection count R(q), cumulative
cheap acceptance count A(q), and live cheap count H(q), counting only
decisions along the path. At each stage the live size N is independent
of q. The three counts start at (0,0,q). A local insertion increments H
if cheap. A min pop transfers one unit from H to R if H > 0. A max pop
transfers one unit from H to A if H = N before the pop.

As q increases from 0 to s in unit steps, exactly one count increases
by one at each step. In order, the increments belong to

    R repeated r times, H repeated h times, A repeated a times,

where r+h+a=s. Initially all increments belong to H. Insertions
preserve this sequence. At a min pop, if H(0)>0 every trajectory
transfers one unit, and if H(s)=0 no trajectory does. Otherwise the
transfer happens just when q>r, changing the first H increment into an R
increment. At a max pop, if H(0)=N every trajectory transfers one unit,
and if H(s)<N none does. Otherwise the transfer happens just when
q≥r+h, changing the last H increment into an A increment. This proves
the invariant, including the case h=0. In particular

    r = R(s) − R(0),     a = A(s) − A(0),
    R(q) = R(0) + min(q,r),
    A(q) = A(0) + max(0,q−(s−a)).

The live count follows by conservation. These formulas determine both
kinds of decisions even if **no** live item remains. The high and low
runs supply the endpoints q=0 and q=s at every real threshold, using
formal infinities for dummy keys. Thus any replacement path with the same
extreme data has the same three counts at every threshold for every
incoming Q. Taking successive differences in the actual strict key order
gives the status of each individual label, including those of Q.

## Constructing the replacement

[Two.PathProof.monotone and separated](../../LinearMatroid/TwoPathGroups.lean)
derive the status ordering and X < Y from threshold jumps.
[TwoPathHistogram](../../LinearMatroid/TwoPathHistogram.lean) counts the groups,
[TwoPathSummary](../../LinearMatroid/TwoPathSummary.lean) proves the size bounds,
and [Two.summarize](../../LinearMatroid/TwoPath.lean) assembles the replacement.

At every stage the sorted low-run live vector is coordinatewise at most
the sorted high-run vector. This holds initially and is preserved by
inserting a common key and by removing the same extreme coordinate.
The status of a local label can therefore only increase in the order

    rejected < live < accepted

from the high run to the low run. Indeed, while present in both runs,
if it is the minimum in the low run it must also be the minimum in the
high run. If it is the maximum in the high run it must also be the
maximum in the low run. At the first pop removing it from either run
these are exactly the two cases that could otherwise violate the order.

Separate the labels of constant status. The other labels split into
three sets according to their high and low statuses.

| Set | High run | Low run |
|---|---|---|
| X | rejected | live |
| Y | live | accepted |
| Z | rejected | accepted |

Every x in X is smaller than every y in Y. If x arrived first, it was
still present when y was popped as a maximum in the low run. If y
arrived first, it was still present when x was popped as a minimum in
the high run. Simultaneous arrivals allow either argument.

Write f for the number of incoming items rejected in the high run and
g for the number of incoming items accepted in the low run. By equality
of total pop counts, the low run rejects f+|X|+|Z| incoming items and
the high run accepts g+|Y|+|Z| incoming items. Thus

    W = s−f−g ≥ |Z| + max(|X|,|Y|).

Use this schedule on the incoming Q.

| Batch | Arrivals | Reject minima | Accept maxima |
|---|---|---:|---:|
| 1 | none | f | g |
| 2 | Z | size of Z | size of Z |
| 3 | X and Y | size of X | size of Y |
| 4 | constant live labels | 0 | 0 |

In both extreme runs, batch 1 leaves W incoming items. Batch 2 rejects
all Z in the high run and accepts all Z in the low run. Its opposite
pops use incoming items. It leaves W−|Z| incoming items in either case.
In batch 3 the high run rejects X and accepts incoming items, while
the low run rejects incoming items and accepts Y. These statements use
the displayed size bound and the ordering X < Y. All requested pops
are legal since the sizes match in every run. Batch 4 adds the remaining
live labels. The constant rejected and constant accepted labels each
get their own detached batch, inserting them from empty and popping all
at the appropriate end. Meld these two empty outputs into batch 1.
Include internal side rejections and acceptances in the detached batches.

This reproduces every extreme status and hence the full response. In
the threshold proof detached constant decisions can be added to the
counts at the end, since they are independent of q. The replacement
uses at most six batches regardless of s, path length or the number of
alternations of the two kinds of pops.

## The whole tree

[Two.binary](../../LinearMatroid/TwoBinary.lean) reduces the input to
singletons, binary melds and pop batches. The proof in
[TwoBatch](../../LinearMatroid/TwoBatch.lean) traverses this tree bottom up.
A partially processed subtree with n labels consists of a closed base
of h batches and a pending path with m side labels. Its invariant is

    B·h + 6m + 12B ≤ 18n.

The comparison budget so far is B(n−m). The pending labels have not
yet been compared. There are at most B of them after trimming.

* A subtree with B < n ≤ 2B can start with all n labels pending and
  an empty base. The invariant holds because n ≥ B.
* A small side adds its entire size to m. A pop adds zero. Whenever
  m exceeds B, close the path and reset m to zero. The extra six
  batches cost at most 6B in the invariant, covered by the old 6m.
* At a fork with two large children, close each child's path even
  if short. Each child spends at most 6B of its 12B reserve.
  Joining the two bases restores the 12B reserve at the parent.
* At the root close once more. The unused 6B gives the stated bound.

[Two.compressSix](../../LinearMatroid/TwoBuffer.lean) pools the decisions
internal to side subtrees with the two detached batches already present
in the path summary. No seventh or eighth batch is needed.
[Two.queryBound](../../LinearMatroid/TwoLocal.lean) charges at most Bm
comparisons per closure since m ≤ 2B. The same comparisons sort all
fresh arrival lists in the resulting batches.

[Two.batch_bound](../../LinearMatroid/TwoBatch.lean) gives equality at every
threshold. [TwoHeap.same_of_eval](../../LinearMatroid/TwoPathBags.lean) recovers
the labelled bags. Run `lake build` and `lake env lean Audit.lean` from
the repository root to check the proofs and inspect their dependencies.
