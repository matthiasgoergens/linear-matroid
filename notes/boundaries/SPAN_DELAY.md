# How much rank does it cost to suppress external winners?

[Adaptive contraction](ADAPTIVE_SHIELD.md) closes the common price gap
with O(u log(2+h)) comparisons on the u unmarked keys for at most h
marked wins. [Series pairs](SHIELD_REDUCTION.md) encode arbitrary basis
optimisation in this task even when all unmarked labels always win.

[Row delay](../layouts/ROW_DELAY.md) can use arbitrary temporary contractions.
They can be dependent, can come from outside the block, and can
change completely at every checkpoint. The price is **added rank**.
This gives a way to exploit comparison information that is invisible
in the original exchange graph.

## A minimax question about a partial order

Fix a matroid, a contracted set C, a strict partial order P on all
labels, and a marked set X. Write Aₓ for the **unmarked** strict
P-predecessors of x. The aim is to prevent every marked label from
winning in a cheap-first greedy scan. Define

    d(P) = min { r(W) − r(C) : W ⊇ C,
                 x lies in cl(W ∪ Aₓ) for every x ∈ X }.

All labels, including contracted ones, can be scanned since contracted
labels are loops. Compute d and a minimiser for free by structural
search. For an extension π of P let h(π) count marked winners with
only C contracted. Then

    max over π of h(π) ≤ d(P) ≤ r(E) − r(C).                 (1)

In fact d(P) is exactly the cheapest single contraction suppressing
all marks simultaneously in every extension. Sufficiency follows
by the rank test. For necessity take a particular x and put just
its strict P-predecessors before it. Such an extension exists by
the ideal property. All marked predecessors lose, so can be skipped.
The remaining predecessors must span x modulo W.

To see the lower bound, going from C to W can only remove winners
since every greedy test acquires more predecessors. The count
removed is exactly r(W)−r(C), by the ranks of the two scans.
This pays for all h(π) suppressed winners.

**Exact price with full information.** For one order take W to be C
together with the marked winners. No new winner can appear. All marked
winners have become loops, and the price is at most h. This proves
equality for a total order.

**Nested flats suffice.** Suppose the flats cl(C ∪ Aₓ) for x ∈ X
form a chain. There is then a single extension π attaining d(P).
List the marks by increasing flats, breaking ties compatibly with P.
This respects P on marks since x preceding y implies Aₓ ⊆ Aᵧ.
Before each mark insert its as yet unlisted unmarked predecessors
in any compatible order. Their marked prerequisites have already
appeared by transitivity. Append the remaining unmarked labels.

Every unmarked label before x is now in cl(C ∪ Aₓ), even if its
comparison with x was unknown. Contract the marked winners of π in
addition to C. All marks lose in this new scan and can be skipped,
so x is spanned by W and the unmarked labels before it. By the flat
property W and Aₓ suffice. This proves the reverse inequality in
(1). In particular a chain of unmarked labels suffices, but we
need not order labels interchangeable in these spans.

**Sharp gap.** Take k ≥ 2 disjoint parallel pairs aᵢ,bᵢ of rank one
each, with bᵢ marked, C empty and just aᵢ before bⱼ for i ≠ j.
Two marked wins would force a cycle, and any one can occur.
Meanwhile W must meet every pair, since A for each mark misses
its entire component. Thus the two sides of the first inequality
in (1) can be 1 and k. Even a perfect bound on the number of
external winners across extensions does not give a comparable
single contraction.

## Use in the hierarchy

Take the two training projections of [row delay](../layouts/ROW_DELAY.md).
Work in one of them with reference D and remaining challengers Y.
At a checkpoint partition, let U be a block, C = D − U and
Q the free greedy winners after contracting C. The internal part
of Q consists of certified global winners. Write a for the sum
over blocks of |Q − U|. This is also the total deficit in internal
certificates relative to |D|.

Choose a common key list K ⊆ Y to be offered explicitly. In each
block mark

    X = Y − (U ∪ K).

Use any transcript P available so far, independently choosing a
minimising W for each block. Let F be the inherited **internal**
certificates inside U from descendant queries in this polarity,
excluding the training answer. Maintain the invariant F ⊆ Q.
This holds initially and persists on moving to a parent, since
releasing rows only shrinks the predecessor set.

1. Contract W ∪ F, where W includes C.
2. Keep the remaining internal labels and K. Omit known global
   losers from the free labels. Solve and retain just the new
   internal winners, keeping F too.

Indeed before omitting anything, this scan can only lose winners
of Q. None of the marks wins by the defining span tests, even
after adding F to the contractions. No global loser can win since
Q itself contains only global winners. Thus all omissions preserve
the optimum. The number of original Q winners lost is at most

    r(W ∪ F) − r(C) ≤ d(P) + |F|.

All |F| inherited winners are among those lost to the scan and
already counted as certificates. Consequently **at most d(P)
internal certificates are missing relative to Q**, with no charge
for inheriting F. In particular we can include F in the starting
contractions for the minimisation and charge only the additional
rank above C ∪ F. This can only improve the bound. No consistency
between W choices at successive levels is required.

Write dⱼ for the sum of those additional ranks and use stars for
the other polarity. The number still undecided is at most

    uⱼ = aⱼ + aⱼ* + dⱼ + dⱼ*.

At the next checkpoint k, rank dispatch costs expected

    O(|Kₖ| + |Kₖ*| + uⱼ R(16^(t+k))).

The rank and distinct-key counts are as in row delay, since all
previous internal winners are still contracted and all previous
losers can be omitted in their own block. The lists can overlap
arbitrarily across blocks. Take no extra contractions and offer all
keys at the last checkpoint. Under the shared anchor range bound
the contributions of aⱼ and aⱼ* already fit the linear recursion.
Thus it suffices at each call on m labels to pay expected O(√(nm))
for obtaining any extra transcript plus

    Σ nonterminal j [ |Kⱼ| + |Kⱼ*|
                       + (dⱼ + dⱼ*) R(16^(t+next(j))) ].

One may minimise the bracket adaptively by unweighted search.
The ranks and the results of past comparisons are available before
choosing K. It remains open how to ensure this budget in general.

## Getting a transcript from arbitrary internal supports

The matching theorem also generalises. As in row delay, we may first
delete certified global losers from Y, since no such label wins
any release. Keep every reference row. Before the comparison cover
step, for each omitted candidate y outside U choose any set of
**internal** labels spanning y together with C. One can also
use inherited winners known in advance and any unmarked labels
already known cheaper than y. Using the available rows of D is
always possible. Include a proposed comparison for each remaining
support label b against y, hoping b is cheaper. Even nonrows can
serve as b. Use two vertex copies per label to distinguish the roles.

Price each pair by its largest checkpoint price across these uses.
Obtain the [priced cover](../certificates/PRICED_WITNESS.md) as in row delay.
List expensive challenger vertices in K, and contract expensive
support vertices inside their own blocks. For unlisted y every
support member is now forced or known cheaper. The cover's
correctness on every consistent order certifies the comparisons
on uncovered edges. Hence these contractions witness the required
span conditions. Each support vertex costs at most one rank unit
per checkpoint even if used by many requests in the same block.
The same geometric price argument applies. In particular the
original row graph is just one choice. This construction requires
the supports for a joint cover to be fixed before running it.

## A separation on a fixed training projection

Over the binary field take basis rows aᵢ,bᵢ,cᵢ for i=1,...,k and
challengers gᵢ=aᵢ+bᵢ, zᵢ=aᵢ, yᵢ=cᵢ+Σₗ aₗ. Put g before z before
y before all rows, with c the dearest group. Use the empty anchor.
Group aᵢ,bᵢ,gᵢ,zᵢ in one cell and cᵢ,yᵢ in another. Put all
four-label cells in the first half and the other cells in the
second, merging halves only at the root. Take k a power of 16,
using padded cells as necessary.

The raw improving graph contains a complete bipartite graph between
a and y, so a matching of size k crosses every nonterminal level
through the horizon. No global loser test can exclude y since all
y win after the g and z groups. In contrast, in a block of the
first half consisting of whole cells, span each external y by the
internal z labels and the forced rows. All these comparisons hold.
Their directions can even be learned with one maximum, one minimum
and one final comparison. In the second half external y is spanned
by forced rows alone, as are all external g and z in either half.
Thus the new primal graph has no active edges at any intact level.
This separates the two graph tests on the specified projection.
It does not assert a lower bound on optimisation, or a separation
averaged over random anchors.

[Lean](../../LinearMatroid/SpanDelay.lean) checks the marked-winner
rank budget, exact price in a fixed order, sufficiency of a common
span witness, and optimality from an extension with no extra
unmarked predecessors outside the known flats. The construction
of the nested-flat extension, hierarchy and
cost bounds are written proofs. [Small checks](../../scripts/check_span_delay.py)
compare the minimum with a dynamic program over ideals and check
the gap on four parallel pairs.
