# Lifting a paired minor through two nested quota problems

Suppose M has no minor D₂ consisting of two independent parallel
pairs. Given **any paired minor of p pairs**, we can certify **p members
and p nonmembers** of the minimum basis of M using at most **70n**
weight comparisons. Break ties once by label. All structural work is
free in this model.

The trick is to undo the deletions. A cheap element in the deleted
part might displace either member of a pair. We give it the chance
to do so by solving a larger nested problem. Then we turn the whole
construction upside down to find losers.

[The circuit test](CIRCUIT_QUOTA.md) extends the certificate result to
exclusion of Dₜ with Dₜ₋₁ witnesses in successive slices.

## Preparing the two problems

In a paired minor the labels are pairs (aᵢ,bᵢ), each a parallel pair
of nonloops after contracting the earlier pairs. Let A be their union.
Write the minor as M/C ∖ D with C independent and C ∪ A spanning M.
Indeed, keep a basis of the original contracted set and delete its
remaining elements. Complete that basis together with the a labels
to a basis of M. Move the extra completion labels from deletions to C.
They are independent over the old contracted set together with A, so
contracting them preserves every rank on A in the minor.

Thus |C| = r − p and |D| = n − r − p. The dual paired minor M*/D ∖ C
has the pairs in reverse order. For each pair, contracting its later
pairs in the dual and deleting its earlier ones gives the dual of the
original slice, again a parallel pair. D is independent in the dual
and D ∪ A spans it by the dual rank formula. D₂ is self-dual.

We solve M/C on **all** of A ∪ D, and M*/D on **all** of A ∪ C.
The ground sets overlap on A. The next lemma explains why both
problems are nested.

## One parallel pair gives one quota

Write rₖ for rank after contracting K and L for the closure of K in M.
If a,b are parallel nonloops after contracting K, then for every X

    rₖ(X) = min( |X ∖ L|, 1 + r_{K ∪ {a}}(X) ).

Both terms are upper bounds. The second is exact if X spans a over K.
Otherwise the nonloops in X must be independent over K. Indeed, take
a circuit among them and contract all but two of its members. The two
survivors are parallel nonloops. The original pair remains parallel
and independent of this new pair since even all of X failed to span a.
This exhibits D₂, a contradiction. So the first term is exact.

For an example of the obstruction, in D₂ take a,b from one pair and
X equal to the other. Both bounds are two and the actual rank is one.

Set Kᵢ = C ∪ {a₁,…,aᵢ} and Fᵢ = cl(Kᵢ) ∖ C. The first i representatives
span the first i pairs over C. Each next pair therefore satisfies the
lemma, and Kₚ spans M. Iteration gives, for X disjoint from C,

    rank in M/C of X = min over 0 ≤ i ≤ p of ( i + |X ∖ Fᵢ| ).

This is the rank of the nested quotas |I ∩ Fᵢ| ≤ i. Scan the layers
in order, retaining at most i labels so far. Each layer adds its
available labels and caps the running count at i, which expands to
the displayed minimum. In particular a paired D₂-free matroid itself
is the [staircase](PAIR_STAIR.md), since no later endpoint belongs
to an earlier flat. More generally **if p = r then M is nested**,
even with arbitrarily many extra labels.

## Lifting and finishing

Minimise in the first projection. Each of its p winners raises rank
over C together with all cheaper labels. By diminishing returns it
raises rank over the cheaper labels alone, hence wins in M. Apply
the same argument in the dual with the total order reversed. Its
p winners are original losers by complementary greedy bases.

The [quota solver](../heaps/DIRECT.md) costs at most 35 comparisons per input
label in each call, hence at most 35(n + 2p) ≤ 70n in total. Contract
the certified winners and delete the certified losers. The optimum
on the remaining minor completes the answer, since the original
optimum is feasible with those choices fixed.

Let P be the largest possible p. Write m = n − 2P. The remaining
minor has rank r − P, corank n − r − P and paired size at most P.
Applying [median recursion](RECIPROCAL_WIDTH.md) there gives

    O(n + m log(1 + min(P, r − P, n − r − P)))

deterministic comparisons. Alternatively repeat the projection while
P ≥ εn for any fixed positive ε, using the current size each time.
The geometric sum is linear. Consequently if worst-case comparison
cost per label is unbounded in the D₂-free class, it is unbounded
already on a sequence with **P → ∞ and P/n → 0**. For each ε the
stopping instances must have unbounded ratios, and bounded P gives
bounded ratios by median recursion. This leaves a genuine gap.

## Finding P without weights

P is also the height of the cyclic flats, counting strict inclusions.
A cyclic flat is a flat whose restriction has no coloops.

For one direction, process C as singletons, then the paired blocks,
then D as singletons. At each prefix take the union of all circuits
in its closure. This is a cyclic flat. Indeed the closure of a union
of circuits adds only elements on circuits inside the enlarged set,
and here those circuits were included already. These flats grow
monotonically. Each pair adds a circuit containing both endpoints
over the preceding prefix, and neither endpoint was in the previous
closure. Thus each pair gives a strict increase.

Conversely, between successive cyclic flats F ⊊ G the restriction
to G after contracting F has positive rank, no loops by flatness
and no coloops since G is cyclic. Take a circuit and contract all
but two members to obtain a parallel pair. Complete a basis in
that slice as in the preparation above. This gives a block order
of singletons and one pair spanning the slice. Concatenate the
orders, including any initial and final unused labels as singletons.
Move all rank-raising singletons to the front and discard all other
singletons. The selected singletons together with one representative
per pair are independent for **every** choice of representatives,
since each choice spans the same prefix. Thus neither endpoint
becomes a loop prematurely, and the dependence of each pair over
its prefix persists. This proves the converse and justifies searching
over block orders.

## Verification

[PairTower.lean](../../LinearMatroid/PairTower.lean) proves the one-step
identity, the iterated rank formula for a supplied spanning tower,
and lifting of each greedy winner. The construction of the towers,
height identity, dual argument and composition of costs are written
proofs here. The quota solver has its own Lean proof.

[scripts/pair_tower.py](../../scripts/pair_tower.py) uses exponential unweighted preprocessing
and the Python quota solver. Run `python3 -B scripts/check_pair_tower.py`.
The check enumerates all 2,053 labelled rank-three matroids on six
elements. For the 893 passing the exclusion it checks the height
identity and both projected ranks on every subset. It checks the
certificates and residual answer on 5,180 orders, including all 720
orders for the matroid with all triples except 012 and 345 as bases.
