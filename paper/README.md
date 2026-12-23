# Selection under Laminar Quotas in 35n Comparisons

[Read the anonymous manuscript](selection.pdf) or start with
[the main LaTeX file](selection.tex). The proof is self-contained.
The figure uses TikZ. References are included in the source.

Build from this directory with Tectonic (tested with 0.17.0).

~~~sh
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

Run `python3 -B check_applications.py` from the repository root to
compare the five reductions against brute-force optima on small inputs.
These tests exercise the Python prototype.

## Matroid structure

[Section 8](structure.tex) characterises open heaps by Higgs lifts and
proves the block substitution theorem. [MELD.md](../MELD.md) maps the
structural results to Lean. [QUOTIENTS.md](../QUOTIENTS.md) records
extensions and open questions. [QuotaFrontier](../LinearMatroid/QuotaFrontier.lean)
checks the greedy step under abstract prefix-rank hypotheses.

## Online synchronisation

[Section 9](meldsync.tex) extends the Sync Heap to destructive meld.
[The implementation note](../MELD_SYNC.md) distinguishes the path and
budget lemmas checked in Lean from the written amortisation proof.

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
  [the model and proof boundary](../RAM.md). The text describes a reusable
  scratch array. The metered solver uses fresh address intervals.

Build and audit the current formalisation from
the repository root with the commands in [RAM.md](../RAM.md).
