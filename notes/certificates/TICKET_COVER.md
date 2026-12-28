# Biasing a comparison cover without paying for the bias

[Uniform first blockers](UNIFORM_BLOCKER.md) cost Θ(n log log n)
expected comparisons in the worst case even on a fan with a fixed
optimum. The cover alone takes expected linear comparisons.

[Priced witnesses](PRICED_WITNESS.md) avoid reporting first
pivots. For public prices the expected bill is at most 1+ε times
the maximum active matching price. Computing many covers together
costs expected O(n plus the sum of minimum cover sizes).

[Resampling a row](MASK_COVER.md) extends the suspension guarantee
to fresh tests, even with a different allowance in each row.

Suppose we are willing to set aside a few keys to make many rows
work. Give each key D tickets and each row one. Shuffle all tickets
and run the [random independent set scan](PIVOT_COVER.md), visiting
each vertex at its first ticket. A key usually arrives early, so is
hard to set aside. Surprisingly the comparison bill is uniform in D.

Use the graph of errors in public comparison proposals on n vertices.
An active edge is a wrong proposal. The scan keeps a live vertex and
retires it and its live neighbours. The neighbours it retires are its
victims. All victims together form a vertex cover. Vertex costs below
are public and unrelated to the hidden weights being compared.

**Theorem.** Give vertex x any positive integer cost w(x), using that
many tickets. Write N for the total and D for the largest cost.
The expected cost of the cover is at most twice the minimum weighted
vertex cover cost. We can compute this particular random cover in
expected O(n) comparisons if every active edge touches a vertex of
cost D. No bound on D or knowledge of which edges are active is
needed. In general the expected comparison bound is

    O(n (1 + H(floor(log₂ w(X))))),

where X is a uniform vertex and H denotes Shannon entropy in bits.
The first bound applies for example to arbitrary costs on the row
side and a common larger cost on all keys. Rational costs work by
clearing denominators.

## Balanced payments

Let f(x,y) be the probability x takes y as a victim. Condition on
all positions occupied by tickets of either endpoint, and all other
tickets in order. Both endpoints must still be live immediately before
the first of those positions. That test is independent of which
endpoint comes first. Consequently

    w(y) f(x,y) = w(x) f(y,x).

Give the edge this common mass. At each vertex the incident mass
is its cost times its probability of becoming a victim, since a
victim has just one pivot. The mass is feasible for fractional
matching with these vertex capacities. Summing it over all edges
pays half the expected cover cost. Any vertex cover pays at least
this mass, even on a nonbipartite graph.

## A short prefix suffices when one endpoint is expensive

Draw a prefix of h = ceil(N/D) ≤ n tickets without replacement. Use
the [ordinary scan](PIVOT_COVER.md) on these h occurrences. Join
copies according to the original edges, with no edges between copies
of one vertex. The kept occurrences project to the kept vertices
of this prefix. Indeed once a vertex is kept, all its neighbours
are retired and further copies change nothing. If a vertex is
blocked, the same earlier pivot blocks all copies. Conditional on
the sampled ticket set its order is uniform.

Use two batched extrema tests per remaining vertex to discard all
neighbours of kept vertices. For each active edge xy let S count
full ticket permutations where both endpoints survive. Distinguish
tickets even of the same vertex. In each such permutation swap any
ticket of x into any of the h prefix positions. Both endpoints
were live before that position, so x now takes y. In the image
the first x identifies the insertion position, and at most N
choices of the other position undo the swap. Thus

    h w(x) S ≤ N · N! f(x,y).

Orient each active edge from an endpoint with w(x) = D. Then its
survival probability is at most f(x,y). Summing gives at most n
expected remaining edges. [Correct all remaining proposals](../batches/BUCKET_GRAPH.md)
in expected linear comparisons and finish the scan without further
comparisons. One can always check the remaining graph this way even
if the cost hypothesis fails. Only the comparison bound changes.

## Spending a suspension budget

Take any bipartite threshold graph, with active edges for keys cheaper
than the corresponding row threshold. Let R and K be the victim rows
and keys. Give the keys weight one and row i weight pᵢ in (0,1],
rational. The preceding algorithm gives, for every fixed subset A
of rows and every fixed key set B,

    E |K| = E Σ_{i in R} pᵢ,
    E Σ_{i in R ∩ A} pᵢ ≤ |B| + Σ_{i in A with an active neighbour outside B} pᵢ.

Just charge the mass at A to B or its remaining incident rows.
For a common p this gives the [threshold cover](THRESHOLD_COVER.md)
row bounds for **every p**, including p tending to zero, with no
transversal solve. An arbitrary witness from a batched extremum
need not obey the same load guarantee as a first pivot.

For a matroid application specify m distinct proposed winners, each
with a known complement of a flat containing it. In each row compare
its target against all other labels in that complement. Suppose g
targets would be minima after ignoring a common hidden set of h
other labels. Set p = 1/j. Removing the victim rows R loses at
most jh of those g targets in expectation. Indeed apply the bound
above to the g rows and the h blockers. Their targets might themselves
be in K because the same labels play both roles. Drop those targets
too. Every remaining prediction wins after deleting K, since all
cheaper surviving labels lie in its flat. Restoring K displaces at
most |K| winners. As E |K| ≤ m/j, the expected score with penalty 95
is at least

    g − jh − 96m/j.

These predictions are independent in the matroid, being winners of
one restriction. For example 4jh ≤ g and 384m ≤ jg give score at
least g/2. The estimates also hold in expectation over preparation
before fresh tickets. Hence on every minor a linear number of such
targets with these budgets suffices by [noisy repair](NOISY.md).
This uses named targets. [Transversal nomination](TRANSVERSAL_NOMINATION.md)
allows the useful targets themselves to be hidden.

## All costs, and recovering actual first pivots

Partition ticket positions into buckets [t,2t) for t = 1,2,4,...
truncated at N. Assign each vertex to the bucket of its first ticket.
Here is a stronger sparsity fact. At the start of each bucket count
all active edges still live with **at least one** endpoint assigned
to this bucket, including edges to much later vertices. The expected
sum of these counts is at most 3n.

For t ≥ 2 call the earlier endpoint x and the later y. Swap the
first ticket of x into any of the t/2 positions of [t/2,t). Then x
takes y. The image with this victim event specifies t from the new
first position of x, and at most t original positions of x are
possible. This charges at most twice the total expected victims
over all buckets together. The first bucket costs at most one more
copy of that total. In particular we may learn the active graph
inside each bucket on vertices live at entry in expected O(n)
comparisons in total, by the sparse correction algorithm.

To pass information between buckets, use an alphabetic binary tree
on the nonempty buckets. At a node solve its earlier child, test
the later vertices against all kept earlier vertices by batched
extrema, discard the victims and solve the later child. Use the
explicit within-bucket graphs at leaves. Each vertex pays O(1)
expected comparisons per ancestor. For bucket populations b choose
depths at most log₂(n/b)+2 by the midpoint code (take a dyadic
interval around the midpoint inside each successive interval of
length b/n, then suppress unary nodes). The cost conditional on the
ticket order for these internal tests is O(n(1+H(B | tape = tape₀)))
where B is the bucket index of X. Its expectation uses at most H(B).

Put L = floor(log₂ w(X)). Given X = x the first position T has
Pr[T ≤ u] ≤ u w(x)/N and Pr[T > u] ≤ exp(−u w(x)/N) for integer
0 ≤ u ≤ N, by sampling without replacement. Consequently
B = floor(log₂ T) differs from floor(log₂ N) − L by an integer
with bounded expected absolute value (geometric lower tail and
doubly exponential upper tail). A sign and unary magnitude encode
that difference in O(1) expected bits, proving H(B) ≤ H(L)+O(1).

**First pivots.** Given the kept set, locate the earliest bucket
of a kept neighbour for each victim by binary search on the buckets.
At each level batch the tests against the left children, using the
two extrema directions. Each victim searches one interval and each
kept vertex belongs to one interval, for expected O(n) per level.
In the identified bucket test all kept neighbours by sparse
correction. Every actual hit is counted in the 3n estimate, since
the victim was live at bucket entry. Choose the first by ticket
position. This gives expected O(n log₂(2+log₂ N)) comparisons for
all first pivots, including O(n log log n) for uniform tickets
at large n. Empty buckets can be omitted. The bound can always be
capped by sorting. A first pivot can take many victims, so even
exact reporting need not produce a large matching.

**Why the cost range matters for witnesses.** Take m public keys
in increasing order and m row thresholds in the m gaps immediately
after the keys, one per gap in a hidden permutation. Use all pairs,
active when the key is cheaper. Give key i cost (8m)^i for i starting
at one, and each row cost one. With probability at least 3/4 all
keys arrive in descending index before any row, by a union bound
on adjacent inversions and on each row beating key one. Then all
keys are kept, every row is a victim, and its first pivot is precisely
its gap index. On every such tape correct first-pivot reports identify
the permutation, requiring at least log₂(m!) comparisons on average
for uniform gaps. This lower bound applies to reproducing the scan
on its given random tape. It says nothing against linear cost for
uniform tickets or for finding only a cover.

## Checks

[TicketCover.lean](../../LinearMatroid/TicketCover.lean) checks skipping
repeats, the prefix substitution and first-ticket tests, prefix
length and counting arithmetic, and the suspension score arithmetic.
The permutation double counts, entropy argument and reductions are
written proofs. [The test](../../scripts/check_ticket_cover.py) exhausts all ticket
words and graphs for three small cost vectors, checking edge balance,
the prefix inequality, weighted approximation and bucket work.
