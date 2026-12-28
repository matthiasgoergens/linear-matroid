# Finding a hidden contraction by its private neighbours

[Random releases](../projections/FRACTIONAL_RELEASE.md#the-cost-of-a-hidden-dense-core) trade the private-degree assumptions for an exact sample solve, charging only the projected rank of marked columns.

In the [rank version of pivot descent](../batches/SUBMODULAR_PIVOT.md)
we have to name the initial contraction before the search. Here we
can charge the rank **after dropping exactly the rows in the hidden
solution**. The condition is that these choices leave enough traces
in the improving graph. A dense graph can help with this.

Fix a reference basis B. Draw the improving graph with columns
x outside B joined to rows b of B that x can replace and beat.
We minimise, with strict tie breaking. Mark rows D and columns H.
The private degree of a mark is the number of improving neighbours
**outside** the marks. Require that after removing the marks every
remaining column has degree at most two. A vertex cover is allowed.

Write ℓ = ceil(log₂(2n)). Fix c > 0. Suppose each marked row
has private degree at least cℓ log₂(2ℓ) and each marked column has
private degree at least cℓ. We may exempt O(n/ℓ) marked rows.
The marks may be chosen knowing the entire order. For any fixed
rational 0 ≤ ρ ≤ 1 and ε > 0 we can specify an auxiliary matroid
of rank w on u labels, every winner lifting to an original winner,
such that on each input

    E[w − ρu] ≥ (1−ρ)|B−D| − r_{M/D}(H) − εn.                 (1)

The comparison cost is expected O(n), with constants depending
on the fixed parameters. Take the best benchmark, including among
exp(O(n/ℓ)) reference bases supplied before the search. The empty
output is always available. No list of possible marks is required.

For ρ = rank(M)/n the [critical density theorem](../prediction/CRITICAL_DENSITY.md)
therefore forces the expected positive part of the best right side
before the εn loss to be o(n), on every critical sequence. A
universal construction giving a linear gain on the required range
of uniformly dense matroids would suffice for the general conjecture.
We have no such construction.

## Why the objective works

Put C = D ∪ H. The public score is

    F(D,H) = r(M) − r(C) − ρ|B−D|.

Changing one mark changes F by at most one, since each rank
increment is zero or one. The score equals the benchmark in (1)
before the tolerance. Contract C. The remaining rows span and
can be dependent. For each remaining column the old fundamental
circuit gives a spanning explanation with certified cheaper rows
and at most two other rows. Indeed after we have found the marks
we can learn the entire surviving improving graph by
[graph correction](../batches/BUCKET_GRAPH.md) in expected linear
comparisons since at most 2n edges survive.

The [predecessor forests](../graphic/PREDECESSOR_FOREST.md) give a
list of size at most |B−D| containing every winner in the contraction.
Restricting to the list preserves rank and answer. Contraction
winners lift by the greedy rank test. This proves the claimed score
for any feasible output, with no private-degree test on the output.

## A dense example

Take even m ≥ 2. Over GF(2) use the identity basis with m rows S
and m rows D. The other columns, in blocks H and Y of size m, have
matrix

    [ J  I ]
    [ I  J ]

where J is all ones. This matrix squares to the identity because
J² = 0 and the off-diagonal blocks cancel. Thus the instance has
two complementary bases and is uniformly dense. Order the blocks
H, S, Y, D, with any internal orders.

The improving graph includes complete rectangles H to S and Y to D.
Every set of rows has at least as many neighbours as rows. Even
after deleting any two arcs per column the ordinary Hall deficit
is at most four, by considering the two rectangles separately.
The [geometric charge](../rivals/GEOMETRIC_PATHS.md) at this basis
likewise gives only O(1) gain. In either rectangle, for t chosen
rows the unscaled deficit is at most t−m f(t), which is bounded
by t(1−f(t)).

Mark D and H. All marks have m private neighbours. The residual
graph is empty. Although H is independent, after contracting D
it has rank one. At ρ = 1/2 the gain is m/2−1, versus zero from
paying half the number of columns. This separates scores at the
specified basis. The block order itself is easy by other methods.

## Reconstruct a short list, then validate one entry

The search works for any public objective in [−n,n] changing by
at most one per mark, with an always available feasible fallback.
No submodularity is needed. Here are details because false negatives
on the two shores have quite different costs.

Take a small rational δ > 0. Sample k = ceil(Kn/ℓ) labels uniformly
without replacement and sort them. K is a sufficiently large constant
depending on δ and c. Work first with ℓ sufficiently large relative
to all constants. Otherwise compare all pairs.

Enumerate each reference and every subset Z of the sample. In
the intended entry Z consists of exactly the unmarked sampled labels.
For each row ask whether any proposed column in Z beats it, and for
each column whether it beats any proposed row in Z. Each question
is a single forecast position on the sorted sample, by taking the
appropriate extreme. Ignore missing proposals. The two directions
can use separate lists. By the [sorted row lemma](../prices/CHAIN_PROBE.md#the-row-lemma)
in O_δ(n) comparisons leave at most δn answers unresolved **for
every entry**, because the log of the total list size is O(n/ℓ).
Mark all positive and all unresolved positions.

Fix an optimal benchmark before sampling. For its intended entry,

* A missed mark of private degree d requires missing all d witnesses.
  This has probability at most exp(−kd/n). Thus the expected number
  of missed columns is at most δ²n and that of missed rows apart
  from exemptions at most δ²n/ℓ, by choosing K large enough.
* A false positive beyond unresolved positions needs a sampled
  unmarked neighbour on a surviving edge. There are at most 2n
  surviving edges. Summing over both ends gives at most 4k expected
  extra marks.

By Markov and a union bound, except with probability at most 3δ,
there are at most δn missed columns, (C+δ)n/ℓ missed rows and
2δn false positives, where Cn/ℓ bounds the exempt rows. Here
take ℓ large enough that 4k ≤ δ²n. In particular the tentative
score is within 4δn of the benchmark for sufficiently large ℓ.

**Validation.** Each entry now specifies a public residual proposal
graph, isolating the tentative marks. On the event above, in one
entry with good score the surviving column degrees can be brought
down to two by removing at most (C+1)n/ℓ further rows and δn
further columns. Indeed remove the missed marks. This is precisely
the asymmetric promise in [capacity menu](CAPACITY_MENU.md).

For every multiple t of δn between −n and n, plus −n itself, run
that algorithm on the entries with tentative score at least t,
skipping empty lists. Use fresh randomness, tolerance δ and row
allowance (C+1)n/ℓ, rounded down. All estimates hold conditionally
on the first stage. Keep the best actual score after adding the
reported deletions as marks. On the good event the grid point just
below the intended score loses at most δn in rounding. In expectation
at most 2δn further marks are needed for the entry returned on this
trial. On failure the loss is at most 2n. The total expected loss
is at most 13δn. Choose δ ≤ ε/13. The proof also gives a bound
without a private-degree threshold whenever the two sums of miss
probabilities meet the displayed budgets.

## Local proposal lists

For a single fixed graph the logarithm can use the public maximum
proposal degree Δ instead of n, taking ℓ = ceil(log₂(2+Δ)).
In fact one can use the maximum number of possible neighbours in
the union of a menu of graphs, with fixed shores. For bounded ℓ
inspect all proposals. For large ℓ the argument above only used
global sorting to order the sampled neighbours of each label.
This is also true of the validation scan, since at any probed row
the competing thresholds are drawn from its own sampled neighbours.

Learn the within-list pair comparisons by batched two-element
[set maxima](../../THEORY.md#verification-and-sampling). With
O(n/ℓ) sampled labels and at most nΔ² requests this costs expected
O((n/ℓ) log₂(2+ℓΔ²)) = O(n). Repeated draws in validation reuse
the same labels. In the capacity-menu proof all constant multiples
of n/ℓ used for sample sizes are still small compared with δn
once ℓ is large. The exponential tail estimates still hold because
n/ℓ tends to infinity and dominates the log menu size up to a
fixed factor. Thus the same tolerance and score guarantee hold.

## Scope of verification

[Lean](../../LinearMatroid/DenseRankCover.lean) checks the private
witness condition for a missed mark, the source of a false positive,
feasibility after repair, and the Hamming bound on the rank score
for every rational density in the stated interval. The probability
estimates, menu algorithm and their assembly are written proofs.

The [checker](../../scripts/check_dense_rank_cover.py) exercises the
forest finish on all 16 even example sizes through m = 32 and
seeded binary and Vámos inputs. All 4,280 applicable contractions
passed, including 3,403 with dependent surviving rows and 825 in
which projecting decreased the rank of the marked columns. The
checker supplies the marks and compares against unrestricted greedy.

[Sampling at the active scale](ACTIVE_SCALE.md) replaces the
proposal degree by the unknown improving degree of unmarked labels
and permits peeling an arbitrary bounded-degeneracy fringe first.
