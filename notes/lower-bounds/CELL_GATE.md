# Probe a list only when it fails

[Charging failed tests](TRACE_ERASURE.md) allows adaptive rows
under a hidden common deletion and measures overlap on the visits
actually made.

[One-sided short proofs after any transcript](MARK_LEVELS.md) suffice
for noisy recovery with no overlap restriction. For the general conjecture
it would suffice to expose constant-length proofs for a positive fraction
of winners in expectation using expected linear comparisons.

Give an arbitrary matroid on n labels some public lists of total
length O(n). The lists need **no relationship to weight order**.
For each target x and each list independently mark a position. There
may be quadratically many such choices. They cost no comparisons.

Consider winners x having a cocircuit through x whose other members
are covered by

* one of O(n) arbitrary shared sets, called gates,
* intervals on at most d lists, each interval containing the position
  marked for x on that list,
* any already known strict successors of x.

The chosen gate and intervals must consist entirely of labels dearer
than x. The gate may be empty. For fixed d and ε > 0 we can include
**all but εn of these winners and at most εn losers**, in expected
linear comparisons on each strict order. There is no promise on the
other winners. We minimise throughout.

In particular the intervals can just be prefixes. Even with one
list per group of employees there may be many possible groups per
target and a different useful part of each group. Charging every
prefix separately to [block deletion](GATE_TAIL.md) could count
an early employee once per prefix. Instead we charge a whole list
once, while still allowing shorter prefixes after a long one fails.

## General form

A cell is a set of labels. At most εn/4 labels may belong to more
than D cells for a constant D ≥ 1. Linear total length suffices.
A claim at x names one gate and uses at most d cells. In each used
cell it requires at most k tests for a constant k, one from each
of k rows fixed for that target and cell. A test requires a subset
of the cell to be entirely dearer than x. Within a row the options
are ordered from weakest to strongest with passing options forming
a prefix in every compatible order. Option zero always passes.
The minima of all nonempty options must already be known or obtainable
together in expected O(n) comparisons. Cells may contain x, though
the required subsets and gate exclude x.

Use exactly the [rank test](GATE_TAIL.md#the-general-rule) with
the required subsets in place of whole blocks. The claim families
can be arbitrarily large. We can use all claims passing the rank
test. Assume d,k ≥ 1 by padding.

For the interval result make each list one cell. Split at the marked
position and take prefixes extending left and right from there. Two
rows suffice. Compute the minimum of **every** interval of each list
in linear comparisons by its Cartesian tree. Scan left to right,
keeping the right spine, popping larger keys and inserting the next
key with the last popped subtree as its left child. Inorder is list
order and parents are cheaper than children. Each key enters once
and leaves at most once. The lowest common ancestor of the endpoints
is in the interval and above all its members. Thus the minima are
known even if the marks are chosen after this scan.

A constant number of possible marks per target and list also works
by using two rows per mark. For example one may allow **every**
interval of length at least a fixed fraction of its list by placing
marks at that spacing, rounding the spacing up. Short intervals
through a designated position are still allowed.

## Avoid probing every target on every list

Compute the gate minima in one batch. For each compatible order
choose one passing witness per covered target, recording blanks
elsewhere. Compress each claim to the set of its at most K = 1+kd
finite test and gate minima. Fix a public representative for identical
key sets. Give the dearest key price one and double for each step
towards cheaper keys. Choose the claim of minimum total price at
each covered target. This picks a passing claim since a single
violating key costs more than all dearer keys combined.

Only L ≤ 2^n binom(n+Kn,n) different records are needed. As in the
[histogram proof](CHAIN_CLAIMS.md#how-to-count-the-possibilities),
the blank mask and total multiplicity of every key determine the
record. Changing any chosen sets at fixed mask strictly increases
total price in the first order, impossible at equal multiplicities.
Structural enumeration may take exponential time.

Set q = ε/(16D), t = ceil(q^(-d)). Initially activate, at each
target with at most D incident cells, every cell containing that
target. Include the other targets outright. **Activation** at (x,i)
means probing its k rows and retaining only claims whose uses of i
are certified to pass. A claim not using i survives. Probes are
described below.

Run t rounds on undecided targets, simultaneously as in the
[gate algorithm](GATE_TAIL.md#try-the-gate-first).

1. Pick a surviving claim of largest gate minimum, treating an empty
   gate as infinity. Omit the target if no claim remains or this gate
   fails. One batched set maximum computation suffices for the round.
2. Test the selected options against x. Include x if all pass.
3. Activate every cell of this claim with a failed option at x.
   This can retain **other uses of the very same cell**.

Include undecided targets on timeout. There are at most
m₀ = k(D+td)n probed rows. The algorithm never probes the full
cross product of targets and cells.

## Paying for adaptive rows

Use the [row lemma](../prices/CHAIN_PROBE.md#the-row-lemma) with a single
pool of copies of the records across all activations. Each record
forecasts the option of its witness on the current row, or zero.
At a row spend at most b probes by binary search on the weighted
median forecast among remaining copies. Each test costs one
comparison with a known minimum. Keep the strongest certified
passing option, starting at zero. If the median passes, continue
strictly above it, otherwise strictly below it.

Keep all initial copies for the next row and add 2^b copies per
survivor of this search. Total weight at most doubles at each row.
Every record whose passing forecast exceeds the certified option
survives with all its copies. These statements hold for **any next
row selected from previous answers**. Thus for each record at most

    (m₀ + log₂ L) / b

rows have such a shortfall. Take b constant large enough to make
this at most εn. The actual record's passing claims can only be
lost through these rows, since while one remains the best gate
passes. Distinct missed targets charge different rows.

## Why the false positives still cost little

At a losing timeout target x, the sets of failed cell IDs in the
t rounds are nonempty and pairwise disjoint. All future uses of a
failed cell are certified, and no failed cell contains x. Mark cells
independently with probability q and delete their entire contents
in the analysis only. If x survives and all failed cells of one round
are marked, the earlier labels remaining avoid that claim's forbidden
set. The gate passed and every earlier member of a required subset
belonged to a failed cell. Thus x becomes a winner.

The [same promotion charge](GATE_TAIL.md#how-many-losers-can-time-out)
applies. Each such x is promoted with probability at least
(1−Dq)(1−exp(−1)) > 1/2. At most qDn+h original winners are deleted
in expectation, where h ≤ εn/4 counts high-incidence labels.
The total number of false positives is at most h+2(qDn+h) ≤ εn.

## What remains

For [noisy repair](../certificates/NOISY.md) it suffices to cover δn winners in
expectation on each two-basis input, choosing ε < δ/97. Constructing
the lists and gates with that guarantee remains open. In particular,
the option order matters. The argument does not allow arbitrary
subsets of a cell merely because their minima can be computed.

[Lean](../../LinearMatroid/CellGate.lean) checks the trace invariants for
pruning and disjoint failures and bounds omissions given the charge
to distinct probe rows using [the probe trace](../../LinearMatroid/ChainProbe.lean).
The record count, construction of the traces, probability calculation
and overall complexity here are written proofs. [The test](../../scripts/check_cell_gate.py)
uses sampled records including the actual one and direct extrema on
binary examples with prefix options.
