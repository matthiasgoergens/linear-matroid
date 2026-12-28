# Which Comparisons Still Matter for Matroid Optimisation?

[Read the standalone manuscript](components.pdf) · [LaTeX](components.tex) ·
[Proof guide](../notes/exchanges/SWAP_COMPONENTS.md)

Build with `tectonic components.tex`. This second paper treats comparison
histories, the finest local partition and its relation to ordered matroid
connectivity. It is independent of the quota paper.

# Linear-Time Selection under Laminar Quotas

[Read the focused article](laminar.pdf) · [LaTeX entry point](laminar.tex)

The first paper asks how to select under a hierarchy of quotas without
sorting. The comparison theorem is the main result. The paper gives
the tree implementation, five reductions and the online extension
to destructive melds. The Sync Heap application uses the offline
algorithm to evaluate every previously unobserved branch once.

[The extended research draft](selection.pdf) includes the same proofs
plus a section on quotient pairs and an outlook on alternating
truncations. It is a working document, not a second submission.
[Publication plan](PLAN.md)

The two versions share the body of [selection.tex](selection.tex).
Build from this directory with Tectonic (tested with 0.17.0).

~~~sh
tectonic laminar.tex
tectonic selection.tex
~~~

The draft follows the [SODA 2027 review format](https://www.siam.org/conferences-events/siam-conferences/soda27/submissions/).
The submission deadline for that edition has passed. Check the intended
venue's current rules and update the disclosure to reflect any further
work before submitting. The PDF omits identifying links to this checkout.

## Applications

[Section 7](applications.tex) gives five reductions with their input
representations and output reconstruction costs. Market clearing compares
individual bids and asks. Scheduling compares job values. Parentheses
use signed rewards, hierarchical rounding uses fractional parts, and
resource allocation uses explicit marginal gains. These reductions are
mathematical corollaries. The Lean theorems cover the common solver.

Run `python3 -B scripts/check_applications.py` from the repository root to
compare the five reductions against brute-force optima on small inputs.
These tests exercise the Python prototype.

## Matroid structure

[Section 8 of the extended draft](structure.tex) characterises open heaps by Higgs lifts and
proves the block substitution theorem. [MELD.md](../notes/heaps/MELD.md) maps the
structural results to Lean. [QUOTIENTS.md](../notes/structure/QUOTIENTS.md) records
extensions and open questions. [QuotaFrontier](../LinearMatroid/QuotaFrontier.lean)
checks the greedy step under abstract prefix-rank hypotheses.

## Online synchronisation

[Section 8 of the article, Section 9 of the extended draft](meldsync.tex) extends the Sync Heap to destructive meld.
[The implementation note](../notes/heaps/MELD_SYNC.md) maps the Lean proofs of
buffering, forest maintenance, amortisation and the one-queue lower
bound to the paper and explains the charged operation model.

## Companion results

* [Sample and pruning](sample.tex) — [sample volume](../LinearMatroid/TwoEightPick.lean)
  and [pruning](../LinearMatroid/TwoDelete.lean). The text gives a direct
  coupling proof of cancellation.
* [Path compression](path.tex) — [extreme runs](../LinearMatroid/TwoEndpoints.lean)
  and [six batches](../LinearMatroid/TwoPath.lean).
* [Comparison accounting](accounting.tex) — [buffer invariant](../LinearMatroid/TwoWalk.lean)
  and [batch count](../LinearMatroid/LinearShrink.lean). The paper counts
  stretches between forks globally. Lean maintains the corresponding
  reserves locally.
* [Executable statements](../LinearMatroid/LinearRun.lean) — see
  [the model and proof boundary](../notes/heaps/RAM.md). The text describes a reusable
  scratch array. The metered solver uses fresh address intervals.

Build and audit the current formalisation from
the repository root with the commands in [RAM.md](../notes/heaps/RAM.md).
