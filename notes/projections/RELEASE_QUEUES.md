# One selection rule for every release of rows

Suppose we know the optimum basis W. What else do we need to answer
all the questions obtained by forcing arbitrary reference rows in?
Under the hidden group condition of [row probes](ROW_PROBES.md),
**no more comparisons are needed to prepare the data structure**.
Each query is then just ordinary selection on disjoint sets.
Conversely this particular selection rule characterises the condition.

Use a strict cheap-first order, a reference basis B partitioned into
groups G, and write F(J) for greedy after contracting B − J, excluding
the contractions. Thus W = F(B). Define W_G = F(G).

## The equivalence

1. At every actual price prefix P the rank on unseen rows after
   contracting P splits as a sum of uniform ranks on the unseen
   parts of the groups.
2. The W_G partition W. For every J ⊆ B, in each group take the
   cheapest |G ∩ J| elements of W_G after removing B − J. The union
   is F(J).

In fact the selection law alone forces the partition by taking J=B,
since |W_G|=|G|. For example, suppose a group has rows a,b,c,d
and W_G in price order is x,a,y,b with x,y outsiders. Releasing
a,c returns x,a locally. Releasing c,d returns x,y. In particular
releasing only losing rows gives prefixes of fixed queues of outsiders,
regardless of **which** losing rows were released within each group.

### Proof

Write g = |G|, w = |W_G ∩ P|, and q = r(P ∪ G) − r(P).
Each W_G is contained in W by diminishing returns. Under condition 1,

    w = r(P ∪ (B − G)) − |B − G| = g − q.

Indeed the residual ranks sum to |B| − r(P) since B spans,
and the contraction retains all summands except G when added to P.
Summing w gives r(P) at every prefix. Taking consecutive differences
proves the partition. A row winner must belong to its own W_G since
all other projections contract it. If a row loses, it is a loop
immediately before arrival. Uniformity forces the remaining rank
of its group to be zero then and forever after. In particular **if
any loser in G has appeared, w = g**.

For the converse direction assume condition 2. The same last assertion
follows without uniformity. Freeze just a seen losing row b in G.
The free greedy count through P drops by one because b is already in P.
Selection in the other groups stays unchanged. In G, b was absent
from W_G so dropping the capacity by one only decreases the count
if w = g.

Now in either direction put C = B − J. Within each group let c count
frozen rows, a the ones already seen and h the seen frozen winners.
Either a = h or w = g. Hence

    c + min(g − c, w − h) = w + min(c − a, g − w).

The first minimum counts the proposed selection through P. Sum over
groups and use |C| + |F(J) ∩ P| = r(P ∪ C) and Σ w = r(P).
The proposed counts are correct exactly when

    r(P ∪ C) − r(P) = Σ min(|(C − P) ∩ G|, g − w).

This is condition 1 as C varies, with the capacities identified above
in the forward direction. Equality of counts at every prefix is
equality of sets. This proves both implications.

### Recovering the lists

Given W, search for any partition into sets Y_G of size g with
(B − G) ∪ Y_G a basis. The W_G witness existence. At every P,

    |Y_G ∩ P| ≤ r(P ∪ (B − G)) − |B − G| = |W_G ∩ P|.

Both sides sum to r(P), so every inequality is tight. Consecutive
differences give Y_G = W_G. This is the
[feasible assignment argument](PREFIX_BLOCKS.md) applied to the
answer basis, which may overlap B. The lists are unordered. Sorting
them could cost a sorting budget even in one uniform group. If the
partition is hidden, the singleton nominees in ROW_PROBES suffice
after expected linear comparisons. Splitting off a self-nominating
row preserves condition 1 because it is a coloop until seen and
absent thereafter.

## Finding the answer from covers

There is a way to use much weaker information *before* knowing W.
For each group suppose we can supply a set D_G containing G and W_G,
possibly with many false positives. In M/(B − G) find the first
price at which the prefix of D_G has rank g. This is the price
of the last member of W_G. The full prefix reaches rank g exactly
there and restricting to D_G preserves all projected greedy winners.

**All rows of G up to and including this price win, and the rest
lose.** Indeed a losing row could only arrive after saturation,
and a winning row belongs to W_G. This is why the bottleneck alone
suffices, even if the projection restricted to D_G is complicated.

Find the bottleneck by median selection. If the prefix through the
median spans, save the median as a possible answer and recurse
strictly below it. Otherwise absorb that prefix into the rank test
and recurse strictly above it. Return the last saved median on
exhaustion. The work sizes halve, so this costs O(|D_G|) comparisons
including the final partition of the rows.

Run the same procedure on the complement basis in the reversed dual,
complementing its row answers. **Linear total cover size across
the two orientations gives linear comparisons**, plus preparation.
Use ordinary [verification](../../THEORY.md#verification-and-sampling)
and fall back on failure to make the solver always correct, with
the expected linear guarantee on the promise. One orientation alone
only classifies its own rows.

For a free cover include every outsider whose fundamental circuit
meets G. All other outsiders are loops in the projection. Thus a
linear number of outsider-to-group incidences suffices, even with
quadratically many individual exchanges. One can also mix strategies.
Groups of bounded size can use the batched row probes on the full
ground set, so only larger groups need covers.

There is a further way to trim these lists. At any tested row price
take a spanning certificate for the projected strict prefix by the
[active cell algorithm](../batches/CELL_SPAN.md), once per group
at expected linear cost. A nonrow in the closure of that certificate
can be discarded **for the search above the cut**, regardless of
whether it was a winner earlier. Keep the certificate contracted
and include every nonrow outside that closure, along with the rows
at or above the cut. Every element outside the closure is necessarily
at or above the cut. If already saturated the search instead needs
the lower side. This does not yet guarantee small lists on arbitrary
orders. In particular a full-rank certificate at a late cut can
contain expensive substitutes for earlier winners.

## Checks and scope

[ReleaseQueues.lean](../../LinearMatroid/ReleaseQueues.lean) proves
the count identity and its sum, the rank versus greedy count
equivalence for a given prefix with the stated count hypotheses,
and the single-freeze saturation arithmetic. The partition arguments,
instantiation of the counts and algorithms above are written proofs.
[check_release_queues.py](../../scripts/check_release_queues.py)
checks 58,628 release cases over all matroids through four labels,
testing the equivalence for every basis, order and partition. For
the 8,195 passing partitions it also tests every individual cover
superset for the bottleneck rule.

[Marked cutoffs](../batches/MARKED_CUTOFF.md) extend the sparse-list
algorithm to prefix tests without uniformity, with a logarithmic
penalty for overlapping lists of superlinear total size.

[Rank bands](RANK_BAND.md) allow a list to omit projected winners
and construct lists by finding large low-rank flats.
