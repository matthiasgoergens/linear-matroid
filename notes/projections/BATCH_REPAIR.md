# Repairing t units of every prefix deficit in one batch

[Sorting both projection unions](SMALL_STABLE.md) finds every stable batch of at most t pivots in deterministic O(n + w log(w+1)) comparisons for actual combined union size w.

**[One projection predicts many](CROSS_RELEASE.md).** One training
solve and the two-row search miss at most a cubic fraction of the
union rank in expectation at small test bias. A common filter charges
for total misses across a random partition of the rows.

Let B be any basis of M, T its complement and t ≥ 1. Use a strict
increasing weight order and write d(P) = r(P) − |P ∩ B| for each cheap
prefix P.

**Theorem.** There is a deterministic choice of a new basis B' with

    r(P) − |P ∩ B'| ≤ max(0, d(P) − t)     for every P.

The choice uses two families of projections. Even exponentially many
projections share one comparison filter per sampling level. If the
unions of their answers on restrictions have size at most w per family,
the expected comparison count for the whole batch is

    O(n + w log(w+1) (1 + log(n/w)))                             (1)

for 1 ≤ w ≤ n. In particular, for w ≤ n^(1−δ) with fixed δ > 0,
this is expected linear, even for growing t. The algorithm does not
need w. If t covers the maximum deficit the batch is an exact solver.

The important limitation is the union size. It can be linear already
at t = 1. In that case [single nominations](../repair/PREFIX_REPAIR.md) give a
better bound for one unit. This result addresses acceleration when the
projections overlap heavily. It counts comparisons only.

## Two lists to keep

For every J ⊆ B of size at most t, contract B − J and restrict to T.
Compute the optimum of each of these matroids. Let U ⊆ T be the union.
Independently do the same in the dual with the order reversed, using T
as its basis. Let V ⊆ B be the resulting union. It suffices to use J of
size exactly min(t, |B|) in the first family and similarly in the second,
since a greedy winner survives removing some contractions.

Freeze B − V in and T − U out. Solve the remaining minor on U ∪ V by
sorting, and lift by adjoining B − V. This is B'. The frozen decisions
are provisional. The construction would be unsafe if we simply asserted
that all projected winners were global winners, because we also made
restrictions.

## Why the two sides work together

For X ⊆ T and Y ⊆ B set

    g(X,Y) = r((B − Y) ∪ X) − |B − Y|.

This is the maximum number of outsiders from X that can simultaneously
replace rows in Y. It is monotone in both arguments. The dual rank
formula gives g(X,Y) = g*(Y,X), with B and T interchanged in the dual.

**Clipping lemma.** For an increasing prefix X of T and *any* Y ⊆ B,

    g(X ∩ U, Y) ≥ min(t, g(X,Y)).

Put s = min(t, g(X,Y)). Choose s members of X independent over B − Y.
Complete them and B − Y to a basis using B. This omits s labels J
of Y. Thus g(X,J) = s, and the projected greedy optimum for J already
has s members in X. All are retained in U. Monotonicity gives the claim.

For a global prefix P take X = T ∩ P and Y = B − P. Then d(P) = g(X,Y).
Apply the lemma once, followed by its reversed dual with the arbitrary
argument **X ∩ U**. This gives

    g(X ∩ U, Y ∩ V) ≥ min(t, g(X ∩ U, Y)) ≥ min(t, d(P)).

The quantifier on the second argument is essential. The two families
need not have chosen the same exchange witnesses.

The left side is exactly the increase in the prefix count on passing
from B to B'. Indeed the lifted count is

    |(B − V) ∩ P| + r((B − V) ∪ (P ∩ (U ∪ V))) − |B − V|,

and subtracting |B ∩ P| gives that expression. This proves simultaneous
progress. If g(X,Y) ≤ t, the count now equals r(P) exactly.

## One filter for an arbitrary family of matroids

The following comparison lemma also works for unrelated matroids on
the same labels with the same priorities. Define w to bound the size
of the union of their greedy optima on every common restriction, in
the given order. Alternatively maximise over orders for an unweighted
parameter. Use the larger of the two bounds for (1).

On a ground set L take an independent half-sample S, and recursively
find every optimum on S. Stop on the empty ground. For every x in L,
retain x if **any** matroid fails to span x by its cheaper sampled
elements. Sort all retained labels once and run each greedy algorithm
on this common list for free. Every full winner is retained, by
monotonicity of closure. Almost-sure termination follows from geometric
decay of the expected sample size.

The filter costs expected O(|L|) comparisons regardless of the number
of matroids. For x in any sampled optimum, or outside any sampled span,
keep it unconditionally. Otherwise, for each matroid take the support
of x in its sampled basis, i.e. the fundamental circuit less x. Greedy
spans each sampled prefix. Consequently x can be discarded exactly
when **every member of the union of these supports** is cheaper than x.
This is a single set maximum query followed by a comparison. An empty
union requires no test. There is at most one set per label, so the
[set maxima bound](../../THEORY.md#verification-and-sampling) applies. Forming
the supports can involve exponential unweighted work.

Let K denote the retained set and W(S) the union of sampled optima.
Retention of x ignores its own coin, and K ∩ S = W(S). Thus

    E|K| = 2 E|W(S)|.

This counts a label once regardless of how often it is selected.
There is also a tail bound. In increasing order, expose the coin only
for retained labels. An unretained sampled label changes no span in
any matroid, so skipped coins are irrelevant. Each exposed success
adds one label to W(S), giving at most w successes. Therefore the
expected sorting cost is O(w log(w+1)), by the exponential binomial
tail beyond 4w trials. Equivalently sum the probabilities that k fair
trials contain at most w successes, weighted by O(log(k+1)).

The expected sum of input sizes is at most 2n. For the first
ceil(log₂(n/w)) sampling levels charge the sorting bound above. From
then on the expected input size is at most w and halves each time.
For explicit tail accounting let N be the size at any such level,
a binomial variable of mean μ ≤ w. Sorting even the entire level costs
O(μ log(w+1)) in expectation, since

    E[N log(N+1)] ≤ μ log(2+μ)

by singling out one included label and applying Jensen to the others.
Summing proves (1), including the final sort on U ∪ V.

## How large can the union be?

On a uniform matroid every projected optimum consists of an initial
segment of the same order, of length at most t. Here w ≤ t, even
though the number of projections can be exponential. Taking
t = floor(√n) improves every sufficiently deficient prefix by at
least floor(√n) with expected linear comparisons. Single nominations
can gain only one on the same input. Ordinary selection already solves
uniform matroids in linear comparisons.

For disjoint parallel pairs, use one label per pair in B. The one-row
projections select every outsider. In contrast, single nominations
solve the instance in one round. The cost of the batch is not
automatically small on the [nearly flat inputs](../pivots/FLAT_PREFIX.md).

## Checks

[BatchRepair.lean](../../LinearMatroid/BatchRepair.lean) proves the common
filter safety and exact half-sampling identity, rank preservation by
retained greedy jumps, existence of the required projection, the
clipping inequality and joint progress given the two dual rank identities.
The representation of the dual, sorting cost and implementation of the
set maxima calls are written arguments. [scripts/check_batch_repair.py](../../scripts/check_batch_repair.py)
tests the recursive filter and every prefix on 15,360 ordered binary
batches and 1,000 Vámos batches. The tests evaluate set maxima by scans.

[Projection width](PROJECTION_WIDTH.md) gives an order-independent
criterion and a graphic example where computing the individual answers
forces sorting even though their union is known without comparisons.

[Union lower bound](UNION_BARRIER.md) shows why finding the smallest
set satisfying the clipping lemma can itself require sorting.
