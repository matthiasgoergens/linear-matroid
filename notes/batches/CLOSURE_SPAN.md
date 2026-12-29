# Learning the consequences of true comparisons

**Update.** [Keeping several options on return](CHOICE_RETURN.md)
matches the one-sided bound for the best direction per target.

[Choosing the direction per target](CHOICE_SPAN.md) gives an exact
comparison bound using the smaller of two hidden legal lengths.

We can replace the integer submodular function in
[cell spanning](CELL_SPAN.md) by **any closure operator**. This lets
the user specify arbitrary implications between comparisons, even
rules requiring several premises together. The cost depends on how
many times we can learn something new on the actual input.

## Theorem

On n ≥ 1 labels in a hidden strict order, write X for the directed
cells (x,y) with x cheaper than y. Fix an extensive, monotone,
idempotent operator cl on subsets of the cells. Call a sequence
legal over B if each term lies outside the closure of B together
with its predecessors. Let

    R = maximum length of a legal sequence from X over ∅.

Find H ⊆ X with cl(H) = cl(X). On each input the expected cost is

    O(n log₂(2+R/n))

comparisons, without knowing R. The algorithm is always correct.
Structural work is free. In particular the closure may use exhaustive
search. Only **true cells** can be terms in the length bound. The
closure itself may include false cells. Its contents mean that a
cell is redundant for this task, without necessarily certifying its
direction.

An integer submodular rank gives this closure by zero marginal.
Every legal addition raises the value by at least one. The converse
cost comparison can fail by a large factor, as shown below.

## First solve the one-sided problem

Take centres x and columns y with m total labels counting the two
sides separately. For each x fix any closure on columns. We want
to span Pₓ, the columns dearer than x, using only columns in Pₓ.
Write kₓ for the longest legal subsequence of Pₓ **in decreasing
weight order**, allowing arbitrary skips. Put K = Σ kₓ. The cost
will be O(m log₂(2+K/m)). Reversing all weights is allowed.

A scan takes a key whenever it escapes the current closure. Call
these keys jumps. As usual, skipping a redundant key changes no
future closures. In contrast, retaining a new key can suppress
arbitrarily many later jumps. A scan of a subsequence may therefore
be much longer than the full scan.

### A stopping key certifies a long subsequence

For a positive integer b, on u common columns and a rows, compute
in each row

* an optional stopping key z ending **some** legal subsequence of
  length b in decreasing order,
* the exact greedy jumps strictly before z, fewer than b of them,
  or the full jump list if there is no stop.

A stop need not be a jump in the full scan. For example let a
force both c and d, with no other rules. In decreasing order a,c,d
the subsequence c,d has length two although the full scan takes
only a. We can inherit d as stop and return the list [a].

Recurse once on a common fair half-sample of columns. For each row
retain its returned jumps. Ignore unsampled keys already in the
empty closure. For each other unsampled y find the first returned
jump whose prefix spans y. Use that jump as boundary, defaulting
to the child stop, and finally to the end of the scan. Retain y
exactly if earlier than the boundary. This takes **one** comparison
when the boundary is real, guessed against retention.

Learn the clique on each retained set and scan it. If it reaches
b jumps, make the bth the new stop and output the preceding jumps.
Otherwise keep the child's stop and return all jumps of the merge.
Every omitted key before the child stop was already spanned by its
sampled predecessors, so the merge is exact up to that stop. The
inherited stop still has its subsequence witness in the larger set.

For the cost, imagine exposing the coins in true scan order. Before
each coin, mark the key if not spanned by preceding sampled keys.
Stop marking at the bth marked head. Every retained key is marked.
Indeed strictly before the child stop there are fewer than b sampled
jumps, and the boundary test uses exactly the earlier sampled closure
there. The stop itself need not be marked. There is **no conditioning**
on which child stop was returned. The entire retained count is bounded
by the number of trials to b heads, padded by independent trials as
needed. Its second moment is at most 4b²+2b.

Thus in expectation O(ab²) edges suffice for the cliques and at
most O(ab) guesses fail. Use [graphs with guesses](BUCKET_GRAPH.md)
for the boundary tests and ordinary batched graph learning for the
cliques. Coalesce repeated edges, using any one of the guesses.
At each depth j there are u/2^j expected columns. By concavity of
F(u,v) = u log₂(2+v/u), with F(0,v)=0, the cost sums to

    O(Σⱼ F(u/2^j,ab²)) = O(F(u,ab²)).

Empty columns stop. A full sample can simply count as a dummy level.
Importantly, the centres have not entered any comparison so far.

### Pay for the centres only when needed

Use the [descent and return](SPAN_BATCH.md#truncate-on-descent-repair-on-return)
with this new stopping rule. Guess D ≥ 1 with K ≤ mD. At depth j
take b = D 2^j. Compute the capped lists on the current columns,
then compare each row's jumps and stop with its centre in one graph.

If the stop is absent or outside Pₓ, the jumps in Pₓ solve this
row. Otherwise the stop witnesses kₓ ≥ b. Recurse on just these
unresolved centres and a fresh common fair thinning of the columns.
On return, for each such centre test every column outside the closure
of its child answer, guessing it is outside Pₓ. Adjoin all those
that are inside. This spans everything required.

At depth j ≥ 1 there are at most K/(D 2^(j−1)) centres, since a
subsequence of a restriction is still a subsequence. The expected
total side size mⱼ is at most 3m/2^j. The capped calls and centre
tests together cost O(mⱼ log₂(2+b)) conditionally.

For the return tests, flipping the column coin identifies each
erroneous guess with an essential member of the sampled Pₓ, one
outside the closure of all its sampled peers. All essential members
together, in decreasing order, form a legal subsequence. Thus the
expected number of errors at any return is at most K. The graph
bound charges O(F(3m/2^j,K)) in expectation. Summing proves the
one-sided bound. For unknown K try D = 2^(2^i) with independent
restarts and a budget C m 2^i at attempt i ≥ 0. For sufficiently
large C, once K ≤ mD the timeout probability is at most 1/4 by
Markov. The sum through the first good guess and the geometric
tail give the claimed cost. Every completed attempt is correct.

## Coupling the two sides

As in [cell spanning](CELL_SPAN.md), recursively span the active
cells in a fair half of the rows, alternating rows and columns at
successive levels. Let P be the returned set. For every omitted
row i give the one-sided solver the closure

    Y ↦ {y : (i,y) ∈ cl(P ∪ ({i} × Y))}.

This is a closure operator by monotonicity and idempotence. Freeze P
across the batch. Combine the answers with P. By induction P may be
replaced inside cl by all active cells of the sampled rows. This
proves correctness.

**Sampling inequality.** Let Xᵢ be the active cells in row i and
X(S) their union over i in S. Let w(i,S) be the longest legal
sequence from Xᵢ over X(S), in the row's scan order. For a fair
sample S the batch parameter satisfies

    E K = E Σ_{i outside S} w(i,S)
        = E Σ_{i in S} w(i,S−i) ≤ R.

The equality flips i's coin. For the inequality concatenate the
witness sequences for sampled rows in any order. Earlier rows
supply only a subset of the base against which the next witness
was legal. It remains legal by monotonicity. All its terms are
true cells. This is why we charge subsequences of actual inputs
rather than arbitrary chains inside their closure.

In fact R can be restricted to concatenations of distinct row
blocks, each in decreasing column order, or distinct column blocks,
each in increasing row order, taking the larger maximum. Both
patterns persist under restriction. Every two levels both expected
side sizes halve. Jensen and the same geometric sum now prove the
theorem.

## Application to candidate bases

Take all bases still possible after preparation. For a fixed centre
x, each candidate A in which x loses requires every exchangeable
winner to be cheaper than x. Take these partner sets as one family.
A column y covers all sets containing it. Close a set of columns
by including every column whose coverage is already included.
The one-sided solver identifies exactly which candidates violate
a requirement at x. Running it on all x leaves just the optimum,
since the absence of improving exchanges characterises optimality.
An exponential number of candidates is harmless for structural work.

In this application kₓ is the maximum length of a sequence of
dearer keys y₁,…,yₖ in decreasing weight order where for each j
some candidate partner set contains yⱼ but none of y₁,…,yⱼ₋₁.
This gives a sufficient condition Σ kₓ = O(n) with **no menu size
bound** and no need to order the returned witnesses. More generally
one may assign each required exchange to either endpoint, using
the reversed solver for winners. Known correct comparisons can be
omitted. Only the length of such sequences of actual violations
counts. Finding an assignment and preparation with linear total
length on all matroids is open.

For example in a balanced uniform matroid with all bases present,
each of the cheapest n/2 labels admits n/2 successive witnesses
among dearer labels, since one can fill a partner set of size n/2
while avoiding the earlier witnesses. The unprepared one-sided
parameter is quadratic even here. The exact [span barrier](../lower-bounds/SPAN_BARRIER.md)
also survives the change of model. Its adjacent-swap argument
charges each neighbouring pair of answers to a cell outside the
closure of the other fundamental exchanges at one endpoint. Those
charged cells in any order are a legal sequence.

## First blockers in arbitrary lists

For a [prefix search](PREFIX_PROBE.md), let x want all entries of
its list cheaper than itself. A blocker is a dearer entry. Close any
listed key to itself and the entire suffix following it, making
unlisted keys free. Spanning the active keys identifies the first
blocker exactly, since no later key can span it. In decreasing weight
order a legal subsequence of blockers moves strictly left in the list.
Thus kₓ equals the length of a longest **increasing** subsequence of
blocker weights in list order. Safe entries do not count at all.

Consequently for O(n) arbitrary lists with total such length K we
can find every first blocker in expected O(n log₂(2+K/n))
comparisons. Repeated targets can use separate copies with the same
comparison oracle, since no list contains its own target. For fixed
d remove each first blocker and repeat d times, reversing weights
for the other direction as needed. Deletion cannot increase the
subsequence length. This certifies the longest prefix with at most
d blockers on every list, simultaneously for all forecasts.

## A gap between the two parameters

Here is a closure where even the smallest integer submodular
representation overcharges. Use a complete binary tree of depth d.
Give each nonroot node its own cell. Close a set on a single branch
by taking all nonroot ancestors as well. Any incomparable pair closes
to the entire ground set. Other cells are ignored and always closed.
The longest legal sequence has length at most d+1, since until the
last term the deepest node must move strictly down the tree.

Suppose a normalised monotone integer submodular function induces
exactly this closure by zero marginal. Write v for its total value,
and g(u) for v minus its value on the path down to u. At a leaf
g ≥ 1 for d ≥ 1. At a parent u with children s,t, their two paths
intersect in the parent path and their union spans everything.
Submodularity gives g(u) ≥ g(s)+g(t). Thus v ≥ 2^d. Such a
representation exists by counting leaves whose paths fail to contain
the chosen set of relevant nodes, a coverage function.

Use distinct cells directed from the cheaper half to the dearer
half of the labels and choose d with 2^d of order n² small enough
to fit. All tree cells are active. The new length is O(log n)
while every such representation pays Ω(n²) value. This separates
the numerical parameters for the same closure. It gives no lower
bound on comparison algorithms.

## Checks and scope

[Lean](../../LinearMatroid/ClosureSpan.lean) proves legal concatenation,
the packing inequality and the fair-coin bound for arbitrary
witnessed charges using monotonicity alone. The capped algorithm
and its cost are written proofs.

`python3 scripts/check_closure_span.py` tests random Horn implications,
both sampling axes, every pilot mask and tiny recursive merges.
It checks inherited stops by enumerating legal subsequences.
Active stops trigger a recursive thinning and repair, with independent
pilot choices for individual test rows. The tests cover correctness,
not comparison costs or shared randomness across rows.

[Translated matchings](../adaptive-tests/SHIFT_HEIGHT.md) force superlinear height
for fixed closures even for approximate prediction. Local rules
can require sorting cost to produce any spanning certificate.
