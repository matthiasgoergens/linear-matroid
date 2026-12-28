# Only the disagreements need a simple exchange graph

[Overlapping groups](OVERLAP_SCOPES.md) allow a tester to return
several trees per draw and count each disagreement once.

The [sparse chain theorem](SPARSE_SCOPES.md) asks for a cover of
every exchange at a basis. We can let **both orders** choose which
part of a graph has to be simple. The algorithm never receives the
second order or the chosen vertex sets.

Think of a large exchange matrix. Some rows and columns contain a
staircase and the remaining rows and columns are arbitrary. Suppose
a sizable part of the disagreement with a rival solution lies on
that staircase. We can use it even if pointing out its rows and
columns would cost one bit per label and our budget is much smaller.

## A sufficient condition for linear comparisons

Use the [repeated-key theorem](../rivals/RIVAL_RECURSION.md#the-more-general-repeated-key-theorem)
with V occurrences on m keys, x = V/m and L = 512 + ln x. Fix
constants γ > 0 and 0 < η < 1. The following condition suffices
on all groupings of all dual minors.

* On the actual strict occurrence order P, spend expected O(V/L²)
  comparisons to partition the labels into scopes. Give a public
  menu of **joint** choices of one directed relation per scope,
  of log size O(m log₂(2x)). The menu can depend on the transcript.
  For instance one can give the fundamental exchange graphs of
  every possible optimum by the [count code](SPARSE_SCOPES.md#1-split-the-workload).
* For each strict rival Q with more than V/192 winners changed,
  fix a matching J of P-increasing pairs reversed by Q, **before**
  the preparation coins. A [feasible exchange matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
  is one option.
* In hindsight choose one joint record. In each scope choose disjoint
  sets X,Y and keep the relation on X × Y. Require every retained
  edge to be P-increasing, and the induced matching number of each
  such bipartite graph to be at most t = O(x^(1−η)). The expected
  number of J edges retained over all scopes must be at least γV.

**Conclusion (written proof).** Exact minimum basis takes expected
O(V/L) comparisons, hence O(n) on ordinary inputs. Q can split copies.
The sets X,Y can be arbitrary functions of P,Q and the preparation.
No description length is charged for them. One can take just the
endpoints of the retained requests. All chords on those endpoints in
the chosen relation count. We cannot erase chords selectively.

In particular, for fundamental exchanges one may examine only the
rows G(P) − G(Q) and columns G(Q) − G(P), and even shrink these
further. Relations can also include nonexchanges. Truth is required
only on the selected rectangle. The theorem allows the width to
grow nearly as fast as the average multiplicity.

## Proof

Fix P,Q,J. After preparation fix the record and rectangles by a
deterministic tie rule. Assign independent fair source and target
roles and restrict both sides accordingly. The surviving matching F
has expected size at least γV/4. Fix ε = γ/32, taking γ ≤ 1/2.
We follow [the sparse tester](SPARSE_SCOPES.md), losing at most
εV in expectation at each of four steps.

Use independent label sampling with dyadic probability p between
ε x^(−1+η/2)/2 and ε x^(−1+η/2). Write s for the sample size.
For the joint chain search send the menu index and **only the
sampled part** of the hidden sets, using at most 2s extra bits.
This determines the induced sample graphs exactly. The two searches
in [shared masks](SCOPE_PRICES.md#shared-mask-separate-chains) now
have total description and overhead

    O(m log₂(2x) + s log₂(2+t)).

The expected bill is O(pV log₂(2x)). Use probe budget a sufficiently
large constant times log₂(2x) to make the expected exception count
at most εpV/64. Drop pairs touching the chains. Their expected
number is at most pV by counting sampled endpoints.

The [open-gap argument](SPARSE_SCOPES.md#2-why-the-gaps-are-safe)
applies conditional on preparation and roles. It uses the extra
edges only between endpoints of F, all in the hidden rectangles.
Take the same cutoff k₀ = ceil(A/p²). A constant A suffices because
pt is bounded, so pk₀ ≥ 4t, and the exponential tail still sums
to at most ε per label. Losses from exceptional labels and failed
gap tests each have expectation at most εV.

### Two masks of generators

Work on the nonchain part of one rectangle. A label's slot counts
chain members cheaper than it. Write a(i), b(j) for the true slots
of rows and columns. Ignore isolates inside the rectangle.

1. Apply the [first-neighbour construction](SPARSE_SCOPES.md#3-describe-all-the-slot-bounds-with-a-short-message)
   **inside** X × Y. In increasing slot order cover the newly
   reached active rows with a minimal set of active columns C at
   each slot. Send C, its private row witnesses and the short code
   of the selected slots. All these vertices are active. Hence the
   decoder sees exactly the same adjacency on the witness masks,
   including for the unique matching and the width-t order code.
   On every source i compute p(i), the minimum slot of any adjacent
   column in C, defaulting to chain length. For i in X this recovers
   the first active neighbour slot.
2. Group **active rows by p(i)**. Within each group take a minimal
   subset covering the same active columns as the whole group.
   Each retained row has a private column within the group, so
   at most t rows survive per price. Send their union R as a single
   unordered mask. Their prices are already decoded. For every
   target j take q(j) to be the maximum p(i) among adjacent rows
   in R, defaulting to zero.

For every active edge ij we have

    a(i) ≤ p(i) ≤ q(j) ≤ b(j).

Indeed the first minimum is attained on an active edge. The second
mask preserves a neighbour at price p(i) for j, and every row used
in the maximum has first active neighbour slot at most b(j).
Inactive vertices can receive arbitrary forecasts. With no chain
use zero throughout and send nothing.

Why bother with R? Let active row i see both active columns y,z in
slots 0,1. Only y is selected. An inactive row seeing just z gets
the default price, say 3. Maximising over all rows would demand
that z be above chain member 3. The second mask prevents this.

### Cost and routing

For a chain of length c > 0 each of the three vertex masks has at
most t(c+1) entries. Summing gives at most 2ts per mask. The
slot-order code costs O(ts log₂(2+t)). For the masks one can use
a subset code of length O(ts log₂(2V/s)), with zero cost at s = 0.
Use the actual total chain length in place of s for a public budget.
By concavity the joint menu for the forecasts has expected log size

    O(m log₂(2x) + tpV log₂(2x)) = O(V x^(−η/2) log₂(2x)).

This fits O(V/L²). Train and freeze [as before](SPARSE_SCOPES.md#4-train-briefly-and-batch-the-remaining-comparisons)
with constant depth at least 2/ε. Even a false prediction on an
inactive row causes no problem. The unresolved-row bound applies
to the whole hidden record, and only the active forecasts have
to be true. This costs one final expected loss of at most εV.
The batch costs O_ε(m log₂(2x)) expected comparisons.

The [comb routing](SPARSE_SCOPES.md#5-build-the-tree-then-route-in-hindsight)
therefore gives expected score at least γV/8 at width k₀+2 with
logarithm O(log₂(2x)). The tester never uses Q. This proves the
hypotheses of the repeated-key theorem with exponent one.

## Scope of the result

This removes the cost of identifying useful vertices **within**
a scope. Assigning them to useful scopes is still a separate problem.
For example, in a single scope whose entire relation is a matching,
every hidden rectangle of width t retains at most t requests.
The [hidden translations](../rivals/RIVAL_SHIFTS.md) illustrate why
adaptive preparation is interesting. A universal preparation is open.

[Lean](../../LinearMatroid/HiddenScopes.lean) proves existence of a
thinned cover with private witnesses and the decoded inequalities
from the two coverage and extremum conditions. The sampling, coding
and recursion here are mathematical arguments. The [finite test](../../scripts/check_hidden_scopes.py)
checks 73,395 active rectangles with slot assignments in three by
three graphs. In 4,404 cases maximising over all rows would exceed
an active target's slot.
