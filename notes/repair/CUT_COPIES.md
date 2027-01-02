# Three copies of every future cut

[Small patch closure](SMALL_PATCH_COPIES.md) strengthens this example to optimal partitions and repeated local reductions for sparse samples.

Can the [diagonal filters](DIAGONAL_REPAIR.md) share the cost of
one future cut between the sample calls and the residual? Even
arbitrarily sparse samples can retain **three full copies**. This
can happen simultaneously for every cut of a coarser partition,
for every maximising split of the given blocks.

More precisely, fix a matroid F on a ≥ 2 labels without coloops.
Write r for its rank. Choose integers d ≥ a and g = 3d+1. Fix any
Bernoulli rate p > 0 through one and any failure tolerance ε > 0.
We construct a matroid N with a partition into 2a equal blocks,
paired into a groups, and a strict weight order. For every nonempty
proper set I of groups the corresponding union X has

    λ_N(X) = λ_F(I) + 2d.

With probability ≥ 1−ε, **two sample children and the residual**
each retain this exact value on the trace of every such X. All
three contain F as a minor. Any prescribed matroid can be embedded
this way by first doubling each label in parallel to remove coloops.
The example has no small separations hidden inside blocks.
Every cut with both shores of size at least d has connectivity
at least d. We can also make the initial split value arbitrarily
small compared with the ground size.

This concerns the split on a **given** partition. The algorithm
can choose another partition, can recognise special structure and
can reuse answers. The result rules out a uniform saving from
minor monotonicity and sparse sampling alone.

## Construction

In each of the two blocks of group i put t anchors and t copies
of core label i. Take t very large. Start with the direct sum of

* a uniform matroid of rank g on the 2t anchors of each group,
* F with each element replaced by its 2t parallel copies.

Write f for this rank function and D = ag+r for its total rank.
Define N by

    rank(S) = min(D, |S|, f(S)+d).

This permits d units of nullity and truncates at D. To check the
rank axioms, the value starts at zero and rises by zero or one
per label. Before truncation the increment is one if the current
nullity is below d or the old rank increases. Both events are
decreasing under inclusion. Truncation preserves this property.
For a cut with both sides of size ≥ d, the two ranks sum to at
least D+d. Indeed if a side reaches D we are done. Otherwise use
f(X)+f(E−X) ≥ D, |S| ≥ f(S), and |E| ≥ D+d in the two minima.

Call a restriction populated if each group retains at least
g+d anchors and one core copy. It has rank D. On a nontrivial
union of groups I its rank is

    g|I| + r_F(I) + d.

There are enough labels to attain this and the missing group
leaves room below D. Summing the two sides proves the claimed
cut formula, including on the original ground. Contract g+d
anchors of one group and restrict to one core copy per group.
The rank on a subset J after this operation is

    min(D, g+d+|J|, g+d+r_F(J)) − (g+d) = r_F(J).

Thus population suffices for both conclusions.

## Why all maximisers give the same pools

Taking one block per group on each shore gives two spanning
shores and connectivity D. Any other split misses a group on
some shore, costing at least g in f and recovering at most d.
So these are exactly the maximisers.

On either shore T the opposite shore spans. Hence the contracted
primal pool is empty. The reversed-dual task is (N|T)*. In a
block A of T the complement of its local dual answer in A is
ordinary greedy on A after contracting T−A in N|T.

Give each block the following internal order. Start with g+d
anchors, then one core copy, then the rest. Put these initial
segments of **all** blocks before any of the tails. Break all
remaining ties publicly. Since F has no coloops, f(T−A)=D−g.
Adding the first g−d anchors increases the rank each time to D.
Consequently the dual pool Z contains exactly the rest of each
block. The sample task is the restriction of N to a Bernoulli
sample from Z, in ordinary cheap-first order.

## The three children

Each block offers t−g+d anchors and t core copies for sampling.
For fixed p, the probability of fewer than g+d sampled anchors
or no sampled core copy tends to zero. For example, divide the
eligible anchors into g+d disjoint batches and ask for a hit in
each. A union bound over the 2a blocks suffices. The same coins
can even be attached to labels in advance for all splits. Both
samples are then populated for every maximiser on this event.

The residual is populated **on every draw**. On a shore the
eligible initial segments together comprise 2d anchors and one
core copy per group. They are independent in N. Their total size
a(2d+1) is at most D, and their old nullity is at most a ≤ d.
So no initial pool label is spanned by earlier sampled winners.
All the omitted initial anchors also remain, since only dual
pool rejections are fixed. There are no primal fixings. Hence
the residual is a restriction retaining the initial segments.

We obtain the full factor three pointwise on the success event.
Taking ε arbitrarily small rules out a smaller universal expected
factor too. In particular even using the same coins across the
two shores cannot guarantee a saving if each sample still has
its prescribed Bernoulli law.

## What the example leaves open

The core can contribute much more than the additive 2d if we
allow sufficiently sparse p. Take any d ≥ 1, keep g = 3d+1,
and require 2a(2d+1)p ≤ ε/2. With probability ≥ 1−ε/2 no
eligible initial label on either shore is sampled. All initial
labels survive since there are no loops. Increase t so both
samples are populated except with probability ε/2. This proves
the same simultaneous conclusion even with d fixed and F large.

The three minor embeddings do not give three independent hard
optimisations. For instance, in the original instance we can
discard every anchor after the cheapest g+d in its group and
every core copy after the cheapest d+1 in its group. A further
anchor is spanned by those g+d anchors alone, and a further core
copy by its d+1 predecessors. Linear selection per group makes
the whole reduction in linear comparisons. This illustrates why
a useful potential might count the work left **after** easy local
reductions. The example also does not force duplication to persist
through multiple stages of [the schedule](JUMP_REPAIR.md).

[Lean](../../LinearMatroid/CutCopies.lean) checks diminishing
returns, connectivity, the omitted group bound, local pool rank
and initial anchor increments, prefix independence given the
size and nullity bounds, the copied cut formula and the recovered
minor rank. The construction, dual greedy interpretation and
probability proof are written arguments. A [finite test](../../scripts/check_cut_copies.py)
runs the actual filters with full-order oracles on a triangle
core and checks all eight ordered maximisers and six nontrivial
coarser test cuts for each.
