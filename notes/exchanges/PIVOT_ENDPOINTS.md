# Pair repeated nominations to avoid rescanning unchanged labels

[Three rows cancel two columns](PIVOT_TRIPLES.md) removes the multiplicity cost for double attachments.

Take the [certified pivot algorithm](CHANGED_PIVOTS.md). A long
path of changes can keep arbitrarily many common labels active at
one end. Pair the labels nominating the same neighbour and ask one
more question per pair. Now **arbitrarily many single attachments
are free after the initial linear charge**. Only double attachments
can incur repeated costs.

## A condition on just the initial exchange graph

Use a strict cheap-first order, a reference basis B, and the unknown
optimum G. In the fundamental graph at B call the symmetric difference
D changed and the other labels common. Assume the induced graph on D
has maximum degree two. For A ⊆ D put

    f(A) = number of common labels with at least two neighbours in A.

**Theorem.** If f(A) ≤ C |A| for every A then the optimum takes
expected O((1+C)n) weight comparisons on this input. In fact it
suffices that f(A) ≤ C n^(1−δ) |A|^δ for any fixed 0 < δ ≤ 1,
with the constant also depending on δ. No structural promise is
required for correctness. The algorithm knows neither D nor C nor δ.

For example if every common label touches at most two changes, draw
an edge between its two contacts when both exist. Bounded arboricity
of this multigraph suffices, with no limit on the number of common
labels with one contact. Edges between common labels are unrestricted.
The theorem also allows large individual sets of contacts.

## One extra batch per round

Run the ordinary nominations before each certified batch. Let k be
the remaining number of changes on either shore, m the remaining
ground size. Keep a record of the changed labels already pivoted out.

* Pair rows arbitrarily within each group nominating the same outsider
  y, leaving at most one unmatched. For each pair a,b temporarily
  replace a by y in the reference basis. Ask for the minimum in the
  fundamental cocircuit of b in this temporary basis. Use a separate
  temporary basis for each question. Do the reversed dual operation
  for pairs of columns nominating the same row.
* Retire as common all self-nominations and all paired rows or columns
  certified common by the extra questions. Use only the original
  nominations to choose the maximum certified exchange. Perform the
  exchange and retire its endpoints as in the original algorithm.
* In the **original** graph, if a pivoted label has two pivoted
  neighbours, retire all its remaining neighbours as common. Contract
  common rows and delete common columns. This last inference uses
  the degree promise.

The temporary bases require no weight comparisons. All extra questions
together take expected O(m) comparisons by [shared extrema](../../THEORY.md#verification-and-sampling).
Under the promise every retirement is safe. Without it, abort on
inconsistent instructions and verify the lifted answer at the original
basis of the proposed winners (first check it is a basis). A failed
attempt falls back to the general solver. One can interleave that
solver throughout. Stop on an optimal reference, with no extra pairs
needed in that round.

### Who pays when a pair fails?

If the pair question returns a or b, that row wins and keeps its
status. Otherwise it returns a winning outsider other than y. By the
pivot fill rule this outsider originally touched a or b **at the start
of this round**. Thus at least one of them touched two distinct
changed columns. The dual argument is identical. This reasoning uses
no sparsity assumption.

Let b count all remaining labels with at least two current changed
neighbours, including changed labels themselves. There are at most
2k unpaired non-self nominations as all their distinct targets are
changed. Each failed pair consumes a distinct label counted in b.
Consequently the next size satisfies

    2m' ≤ m + 2k + 2b.

The original batch still gives 4k' ≤ 3k. Equivalently

    m + (2m' + 8k') ≤ 2m + 8k + 2b.

This already proves linear cost if each common label initially
touches at most one change. A pivot can only replace a lost contact
by at most one new contact since the pivot partner has changed degree
at most two. We next localise the charges for more general inputs.

## Where two surviving contacts came from

Let R be the pivoted vertices before the round. In the original
difference graph take the following set A.

1. Include all 2k remaining changed vertices.
2. For each component of the graph induced by R with an original edge
   to a remaining changed vertex, include all its vertices of internal
   degree at most one.

There are at most 4k such components, each contributing at most two
vertices since it is a path or singleton. Thus |A| ≤ 10k.

**Claim.** Every remaining common label z with two current changed
neighbours has two distinct original neighbours in A.

Trace each contact by a walk from z to the current changed neighbour
in the original graph with internal vertices in R. Maintain distinct
first neighbours for all contacts of z. Initially take direct edges.
For a row z, when pivoting row x and column y, keep the walks of
surviving old edges. A new contact v requires the old edges zy, yx
and xv. There is at most one such new contact since x has changed
degree at most two. Extend the old walk for zy by walks for yx and
xv, transferring its first neighbour to v. The latter walks exist
by the same fill rule applied inductively to changed edges, without
needing distinctness there. Column z works in the dual.

A first neighbour still present belongs to A by definition. Otherwise
its retired component touches a surviving change by the rest of the
walk. It cannot have two retired neighbours since z would have been
retired by the last rule. This proves the claim.

Hence b ≤ 2k + f(A). Summing the potential inequality gives

    expected comparisons O(n + Σ_rounds f(A)).

Now k decreases geometrically. Substituting either advertised bound on
f proves the theorem. More generally a bound by any increasing function
of |A| gives a sum over geometric scales.

## An alternative bound by loads

For each common label that ever had two contacts, choose two original
witnesses as above in its **last** round with two or more. Both belong
to A in every earlier round. Indeed, if already retired, their walks
to the later surviving vertices first exit the earlier retired set
towards a then surviving change. Their retired degree can only have
been smaller. Give each chosen witness one unit of load. Write dᵢ
for the resulting loads, of total at most 2n.

The common part of b in each round is at most the sum of the loads
on A. Thus another expected comparison bound is

    O(n + Σᵢ dᵢ log₂(1+dᵢ)).

Group six rounds into epoch j starting at zero. Its starting k is
at most n/4^j. In each of the six positions, loads below 2^j
contribute at most 10n/2^j. A positive load d is heavy in at most
1 + floor(log₂ d) epochs. This argument also works with just one
of the two witness charges per common label.

## The end of a path

In the binary path example of [certified pivots](CHANGED_PIVOTS.md#why-a-constant-number-of-rounds-is-too-much-to-expect)
add any number of extra unit basis rows, each occurring only in the
last outsider column. Place the new rows after all outsiders and
before the old rows. The outsiders still win and all extra rows
stay, by independence after projecting away the extra rows.

In the original algorithm all extra rows nominate the last column.
When the odd indices pivot, their contact transfers to the preceding
even column by binary elimination. They persist for all q rounds.
With pairing, every pair among them immediately keeps one row.
The new bound is linear even if almost all labels are extra rows.
This separates the visit counts of the two algorithms.

The unresolved case includes many common labels touching the same
two changed vertices. Cancelling one shared contact need not cancel
the other in an arbitrary matroid.

## Formal scope

[PivotEndpoints.lean](../../LinearMatroid/PivotEndpoints.lean) checks
walk extension, saturation, the two-contact transfer, the pair
implication given the support rule, the size and potential inequalities,
and the six-round load accounting. The simultaneous walk invariant,
component count, matroid algorithm and expected comparison argument
above are written proofs.
