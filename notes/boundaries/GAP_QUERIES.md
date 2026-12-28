# Comparing just enough to get between two bases

[Simultaneous packet witnesses](../packets/PACKET_SPLICE.md) allow changing
exceptions and transfers between two different endpoint matroids.

[Ordered blocks](BLOCK_CREDIT.md) and [open heaps](../structure/QUOTIENTS.md)
both give the following local problem. On the same m labels we have
two matroids Q and L with nested cheap-first greedy winners

    G(Q) ⊆ G(L).

We know this for every strict order consistent with our comparisons.
Write g = rank(L) − rank(Q). The true local winners lie somewhere
between these extremes. We want to commit G(Q) and discard the
complement of G(L).

**First find any set P with G(Q) ⊆ P ⊆ G(L).** Its size may depend
on the order. We need no matroid whose greedy answer is P. Below:

* There is an exact hitting-set criterion for computing such a P
  by a fixed final round. Even when both endpoints require a clique
  of queries, P can require just a perfect matching.
* Given P, the two remaining tasks are on **disjoint** sets with
  total rank g. We can instead leave some labels undecided and
  reduce the expected recursive volume below m whenever g < m/4.

These are comparison-model statements. Enumerating ideals, bases
and query graphs costs nothing. Ties use a fixed order of IDs.

## An exact test for a batch of comparisons

Let the known partial order be R. For label x consider nested ideals
A ⊆ B, both legal predecessor sets for x. That means x is outside B
and all strict predecessors of x are in A. Make a requirement whenever

    x raises rank in Q over A, but does not raise rank in L over B.

**Theorem.** A fixed undirected query graph suffices to produce P
for every extension of R if and only if, for every such requirement,
x has a queried neighbour in B − A. Moreover the output bit at x
can use just the comparisons incident to x, in addition to R.

For necessity, order A first, then B − A, then the remaining labels
apart from x, respecting R within each part. Insert x immediately
before or after B − A. Both orders respect R and force opposite
bits. They disagree only on the indicated star.

For sufficiency, include x if some extension respecting its star
answers makes x win in Q. All actual Q winners are included. Suppose
x loses in L on the actual order with cheaper prefix B. Take the
cheaper prefix J of a witnessing extension and put A = J ∩ B.
Both are legal prefixes at x and x still wins in Q over A by
diminishing returns. No queried neighbour belongs to B − A, which
contradicts the requirement. The witnesses for different output
bits need not agree with one another.

With Q = L this recovers the [possible-exchange test](../exchanges/SWAP_COMPONENTS.md).
With no prior comparisons, the requirements admit a geometric form:

> For every L-circuit C and Q-cocircuit D, the query graph induced
> on C ∩ D must have no isolated vertex.

Indeed take x in both. It loses in L over C − x and wins in Q over
C − D, since the latter set avoids the cocircuit. Conversely, for a
requirement choose a circuit in B + x through x and a cocircuit
through x avoiding A. The latter exists by extending a basis of A
together with x to a Q-basis and taking the fundamental cocircuit of x.
Their intersection outside x lies in B − A. At the empty transcript
the decoder simply tests whether x raises Q-rank over its cheaper
queried neighbours.

## Matching versus clique

Take k ≥ 3 disjoint pairs. Start with the partition matroid H
selecting one per pair. Let Q be its truncation to k−1, and let L
be the dual of the truncation of the dual of H to k−1. Thus L allows
one extra item from an already represented pair. Q selects the
first k−1 pair minima, H selects all pair minima, and L also takes
the first pair maximum. Querying the pairs suffices.

Every union of two pairs is an L-circuit and a Q-cocircuit. Choose
two such unions with just one pair in common. This forces that pair
edge, proving optimality. Each endpoint alone is connected, since
every two labels share a circuit in L and a cocircuit in Q.
Consequently either exact endpoint in a fixed round requires all
pairs of labels. Here the gap is only two.

Conversely, for uniform ranks 1 ≤ q ≤ l < m, the requirements
include every set of l−q+1 other labels at x (choose |A|=q−1
and |B|=l). Every requirement has at least that size. The exact
condition is minimum degree at least m−1−(l−q). In this case an
adaptive selection can easily beat the fixed-round method.

## Spending the gap once

Given P, minimise in L/P on the complement of P. This gives precisely
G(L) − P, since the optimum already contains P. In parallel maximise
in the dual of Q restricted to P, meaning **(Q|P)***, on P.
This gives P − G(Q), since the restriction retains the optimum.
The respective ranks sum to

    (rank(L) − |P|) + (|P| − rank(Q)) = g.

Thus exact endpoint recovery is one ordinary direct-sum solve of
rank g if keys on P use reversed order and the two parts use a
public relative order. For example the [batch bound](../batches/BATCH_BASES.md)
gives expected O(m) comparisons over disjoint blocks of total size
m when the sum of squared block gaps is O(m). One can also produce
P adaptively, e.g. by solving a simpler intermediate quotient.

For recursion, sample each auxiliary ground independently at rate p,
solve just the restrictions, and use the
[linear Karger filter](../../THEORY.md#verification-and-sampling).
All non-survivors on P are guaranteed Q winners. All non-survivors
outside P are guaranteed L losers. Pass **every survivor**, unordered,
to the residual problem. No exact auxiliary solve on the survivors
is needed. Expected sample size is pm. Expected survivor count is at
most g/p since a label's survival ignores its own coin and sampled
survivors are precisely the sampled winners. These statements hold
conditionally on every prior comparison and choice of P with fresh
sampling coins.

## A sufficient condition for the general conjecture

On an n-label input, prepare disjoint blocks of total size m, with
endpoint pairs guaranteed to bound the true memberships on those
blocks. For example take restriction and contraction of the exterior
at each block, or use more precise bounds from a comparison transcript.
Suppose we can also find intermediate sets as above in the preparation.
Let g be the sum of gaps. Half sampling gives total expected recursive
size, including the untouched labels,

    m/2 + n−m + 2g = n − (m−4g)/2.

So **expected m−4g ≥ c n** for a fixed c > 0, with expected linear
preparation cost on each input, suffices. The usual conditioning
and geometric sum apply when the rule works on every recursive
instance. The two types of calls are ordinary matroid optimisation.
All comparisons within auxiliary calls are original weight comparisons
or their reversals. The residual optimum lifts by adjoining the
certified winners.

For a single block obtained by setting aside u ≤ n/6 arbitrary
labels, take Q to contract them and L to delete them. Then g ≤ u.
One-third sampling gives expected total volume at most 17n/18.
It suffices to hit the circuit-cocircuit requirements of this pair
in O(n) edges, or otherwise compute an intermediate set in linear
comparisons. We do not know how to guarantee this preparation in
general. The uniform example rules out relying just on sparse
fixed queries with an empty transcript and a small gap.

## Verification

[GapQueries.lean](../../LinearMatroid/GapQueries.lean) proves the two-order
obstruction, the star decoder, the empty-transcript form with all
spanning and nonspanning witnesses, and the rank and sampling-budget
arithmetic. The minimal circuit description, example, auxiliary minor
reductions and probabilistic composition are written arguments.
