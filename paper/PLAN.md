# Publication plan

## First paper — Linear-Time Selection under Laminar Quotas

[Manuscript](laminar.pdf) · [Source](laminar.tex)

The question is whether arbitrary branching and two-sided constraints
make selection asymptotically more expensive. The answer is no.
The title emphasises linearity. The theorem still states the explicit
35n comparison guarantee.

The path compression and sampling lemmas jointly prove one algorithm.
Keep them together. Keep online destructive meld as the final application.
Its short proof shows why evaluating a whole fresh branch matters, and
it connects the result to a direction raised by the Sync Heap authors.
The machine-checked companion supports the exposition. Its precise
scope belongs in the proof guide.

Before submission, arrange an independent reading of the manuscript,
especially the path interpolation, the RAM implementation and the
online amortisation. Check related work, author information, disclosure
and the chosen venue's requirements. The earlier code review did not
review this manuscript.

## Second paper — Which Comparisons Still Matter for Matroid Optimisation?

[Manuscript](components.pdf) · [Source](components.tex)

The short note separates the fixed-round question from the local
factorisation theorem. Keep the wheel example. It distinguishes the
finest computational partition from the ordered decomposition of
Srinivasan. The submodular extension construction is classical.
Before submission, check broader prior work on ordered matroids,
submodular systems and comparison complexity, arrange an independent
reading, and confirm authorship and disclosure. No venue is selected.

## What might make another paper

These are research questions with a test for when to start drafting.
The [extended draft](selection.pdf) preserves the structural material
while these questions develop.

* **Optimisation through matroid interfaces.** Can a recursive
  decomposition pass large sets of candidates without repeatedly
  paying for the same labels? Start with [alternating truncations](../notes/structure/QUOTIENTS.md)
  and [interchangeable slots](../notes/structure/PORTS.md). A bound linear in the
  original ground set even when the sum of the interface sizes is
  superlinear would give this paper a clear main result.
* **The cost of partial information.** When should comparisons be made
  before the exterior is known? [Continuation minors](../notes/boundaries/CONTINUATIONS.md)
  and [spoke summaries](../notes/boundaries/SPOKES.md) supply a model and tight examples.
  Look for a theorem covering a broader family of cuts and accounting
  for the cost of discovering the requested contraction.
* **Binary comparison bounds.** Independently check the proposed
  [binary lower bounds](../notes/lower-bounds/BINARY.md) and compare their hypotheses
  with prior lower bounds. Keep [restricted local solvers](../notes/lower-bounds/LOCAL.md)
  separate in any theorem statement. An unrestricted lower bound on
  comparisons and a participation bound have different implications.

Keep the [pivot experiments](../notes/heaps/PIVOTS.md) as a benchmark for simpler
algorithms. Keep the [Gabow computations](../gabow/README.md) in
their own research thread. Neither is needed for the first paper.
