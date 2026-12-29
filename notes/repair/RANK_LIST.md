# Catch any positive fraction of the winners in a short list

Let n be the number of distinct weight keys, r the rank. A key can
label one element or arbitrarily many occurrences. Minimise in key
order with public occurrence tie breaks. Only key comparisons count.

**Theorem.** Suppose an ordinary exact solver costs at most L per
element in expected comparisons, L ≥ 1. On every minor suppose we
can name a list Y with

    E |Y| ≤ C r,             E |Y ∩ G| ≥ α r

in expected O(n + Lr) comparisons on each input, where G is the
canonical minimum basis, C is fixed and α > 0 is **any fixed constant**.
Then exact optimisation costs expected

    O(n + Lr).

Y is a set of occurrences. It need not be independent, no hit needs
to be identified, and its size and success can be correlated. For
example a list of expected size 100r catching one percent of the
winners in expectation suffices. On ordinary matroids it is enough
to supply lists when n exceeds any fixed multiple of r. At smaller
sizes simply return everything.

For [highly connected balanced inputs](../structure/HALF_EXPANSION.md)
with every equal split of connectivity at least half the ground
size minus d, the median reduction would therefore cost O(n + Ld)
if these lists were available on the two resulting low-rank problems
and their minors.

The converse at this cost is immediate. Thus for this rank-sensitive
bound **vanishing recall is the only possible obstruction** in the
sense made precise below. We have no general list construction yet.
The [four-corner bound](ROOT_REPAIR.md) currently includes a factor
1 + log₂ min(L,n/r) on the Lr term for r ≤ n. The
[sample-only obstruction](SAMPLE_POTENTIAL.md) shows why removing it
needs a change to that recursion even for uniform matroids. In this
example ordinary selection supplies a perfect list.

One can take L = O(H log₂(2H)), H = 1 + log* n, by
[future trees](../general/FUTURE_TREES.md). More generally use a common
L on all terminal ordinary restrictions, treating occurrences as
individual labels. For repeated keys, take the bound through n²
occurrences and sort the n keys whenever a terminal problem exceeds
that size. This costs O(1) per terminal occurrence. Fix L for the
whole recursion. The theorem concerns comparisons and allows
arbitrary structural work.

## First sample, then choose a reference

At positive rank independently keep each **whole key** with probability
1/4. Let A be the retained ground, of rank s ≤ r. We need its exact
optimum W. Once we have W, the [occurrence filter](../batches/OCCURRENCE_FILTER.md)
retains every global winner in expected at most 4r occurrences.
For each key test which of its occurrences win with that key added
to A. The result at that key ignores its own sampling bit, and on
sampled keys gives exactly W. Earlier competitors can only increase
on passing to the full problem. For ordinary labels this is just
the Karger filter. Solve the retained restriction with the ordinary
solver and return its optimum.

Find the list **on A**. Solve A restricted to Y with the ordinary
solver, and extend its answer to any basis B of A by independence
checks. Every hit in Y survives restriction, hence B has at least
as many hits on W. This small solve and the final restriction together
use at most (C+4)r terminal occurrences in expectation. Neither is
a recursive appeal to the theorem.

There is a useful weaker hypothesis. It suffices to supply lists
after this draw with expected size O(r) and

    E [s − |Y ∩ W|] ≤ (1−α)r.

In particular losing rank on sampling counts as progress. The list
can use the whole input and need never catch a global winner.

## Two recursive calls with a shared rank budget

Work inside A. Fix B and call its elements rows. Choose an integer
d ≥ 2 with dα ≥ 2. Freeze each row independently with probability
1/d, even when keys repeat. Write U for the frozen set.

1. Solve A/U recursively. Call its answer F, of size s−|U|.
2. For every i in U test if i wins on releasing just i. Let Z
   be the set passing this test. Contract F ∪ Z in A and solve
   the residual recursively. Adjoin the contracted labels to
   recover W.

Every free winner persists when contractions are released. Indeed
the test compares rank before and after adding the label to the
contracted set together with its cheaper predecessors. Releasing a
contraction can only shrink this set. So F and Z are disjoint
subsets of W. To test i, the basis after releasing i retains F
and has room for one more member. Find the cheapest augmentation
of (U−i) ∪ F in A, which may be i. These are at most r simultaneous
set minima over the same keys. They cost expected O(n+r) comparisons
by [shared extrema](../../THEORY.md#verification-and-sampling).
The test works even if several frozen rows have the same key.

**The sum of the two child ranks is exactly s−|Z|.** This is the
reason to contract *all* of F before the second solve. Each of the
two grounds uses only sampled keys. Even if both children retain
all those keys, their combined expected key count is at most n/2.

## The saving

For every row, frozen or free, test whether it wins when forced free,
leaving the other coins unchanged. Let P be the set passing. Each
test ignores its own coin, so

    E |Z| = E |P| / d.

Put k = s−|B ∩ W|. There are at most k outsiders in F since F ⊆ W.
Every row in F belongs to P. Consequently

    |P| ≥ |F|−k = s−|U|−k.

For fixed A and B the expected sum of child ranks is therefore at most

    (1−1/d+1/d²)s + k/d.

Average over list construction and key sampling. Using s ≤ r and
E k ≤ (1−α)r gives at most (1−1/d²)r. In fact the decrease is at
least (α/d−1/d²)r. No independence between k and s is required.

Imagine the recursion generated using mathematical answers. Sum the
conditional bounds over each generation. Total expected rank over
all calls is at most d²r and total expected key count at most 2n.
Stop immediately at rank zero. These finite sums imply almost sure
termination and pay for all list construction, filtering, minima
and terminal solves. Every completed answer is exact, irrespective
of the quality of any realised list.

This also works with a prior and a list guarantee only in the mean
under that prior if every recursive call has the same guarantee
under its conditional law. The next argument uses just one layer.

## What a counterexample to the rank bound must hide

Consider ordinary matroids through size N and a common upper bound
L = L(N) ≥ 1 on their worst expected comparison cost per label.
Let D(M) be the optimal worst-order expected comparison cost. Set

    A₀ = max D(M) / (n + Lr)

over this finite class, and choose a maximiser with a
[hardest prior](../structure/CORE_PRODUCT.md#1-a-lower-bound-including-the-cost-of-connecting).
Use the letter A only for the random quarter as above. Suppose A₀
diverges along a sequence of ceilings. On these priors necessarily

    n/r → ∞,        n/(Lr) → 0,       E s = r − o(r).

Moreover **every** procedure spending o(A₀(n+Lr)) comparisons
in expectation, even with knowledge of the prior, catches o(r)
expected winners of W with any list of expected size o(A₀ r).
The same conclusion holds for the full optimum G.

To prove it, run the preceding layer with arbitrary d and append
exact solvers at price A₀ per unit of child keys plus L times rank.
The algorithms can use the original prior to propose lists. They
remain correct off its support by ignoring list quality. Write h
for the expected number of hits on W, c for list preparation cost,
and u for expected list size. The calculation gives

    A₀ [n/2 + L ((1−1/d²)(r−E s) + h/d − r/d²)]
        ≤ c + L(u+4r) + O(n+r).

Indeed the child rank sum is at most (1+1/d²) E s − h/d,
which even gives coefficient 1+1/d² on the rank shortfall.
For the first two small-ratio conclusions use D(M) ≤ Ln and
the empty list in the inequality, first fixing d then taking d
arbitrarily large. The same argument gives the rank shortfall
and then h=o(r) at the stated costs. For a list aimed at G, draw
the quarter **after** list construction and intersect the list with
it. Each hit persists with probability 1/4.

For instance even after any O(n+Lr) experiment, the expected sum
of the top Cr posterior membership probabilities is o(r), for every
fixed C. This also holds on the quarter given the mask, using the
posterior of W. And the first Cr labels in price order must have
expected rank o(r), since selecting them is linear and greedy fills
their rank. These are conditional restrictions on a possible gap
between the rank-sensitive and ordinary bounds. Failure of linear
optimisation alone does not imply such a gap.

## Checks

[RankList.lean](../../LinearMatroid/RankList.lean) proves persistence,
disjoint savings, the row count bound, the exact weighted own-coin
identity, rank contraction and generation arithmetic. The batched
implementation, algorithmic assembly and hard-prior consequence are
written arguments. The [earlier square](../batches/LABEL_SQUARE.md)
also uses individual row coins and whole outsider keys, with four
recursive corners and a much stronger basis prediction hypothesis.

Run `python3 scripts/check_rank_list.py` for both sampling orders.
It checks sampling first, every resulting choice of basis B, all
single releases by cheapest augmentation, and the exact expected
filter size. For the variant choosing B before sampling outsiders,
it checks the two calls for every fixed
outsider mask, the exact conditional row identity and the final filter
with B always retained. This alternate version has at most n/2+2r
expected child keys, still summable by the rank bound. It checks
393,691 draws, including all labelled matroids through four occurrences
with all ordered key partitions and a repeated-key graphic example.
