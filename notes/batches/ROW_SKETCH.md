# Pay for overlapping projections by total rank

Suppose we can call an exact ordinary matroid solver, paying one unit
per element of its input. Count weight comparisons outside those calls
separately. Both bounds below are in expectation on **each** order.
Structural computation is free.

Take any finite list of matroids on subsets of n common keys in strict
order, n ≥ 1. A key appears at most once per matroid. Let R be the sum
of ranks. We can return **all** unordered minimum bases using

    O(n log₂(2 + R/n)) comparisons outside the solver,
    O(hR + R/s + s⁴ n/2^h) units of solver input                 (1)

for any integer h ≥ 0 and integer s ≥ 1. There is no dependence on
the sum of ground sizes. Every call is an ordinary matroid with a
strict order simulated using the original keys and public tie breaks.
The calls need not be on minors of the inputs.

For 0 < R ≤ n choose s = 1 and h = ⌈log₂(n/R)⌉. This costs linear
overhead and O(R(1 + log₂(n/R))) solver units. Zero rank is free.
For R ≥ n take h = 0 and s = ⌈(R/n)^(1/5)⌉ to pay O(R^(4/5) n^(1/5))
units. In particular an expected linear ordinary solver is equivalent
to an expected linear batch solver when R = O(n). The converse uses
one row. The point of keeping the bill separate is to use (1) **inside**
a proposed linear algorithm, without assuming that algorithm exists.

## First compress a batch of V incidences

Drop loops. Write u for the number of available keys. We claim a bill
of at most

    4V/s + s⁴ u                                                 (2)

and O(u log₂(2 + V/u)) extra comparisons, with empty batches free.

Sample whole matroids independently at rate 1/s. Solve the selected
ones at expected cost V/s. For a key winning in m rows, estimate its
total wins by s times its sampled wins. The error Z before clipping
has mean zero and second moment (s−1)m. Independence across keys
would be false and is unnecessary. From 2s³|Z| ≤ Z² + s⁶,

    2s² E|Z| ≤ m + s⁵.

Clip estimates to the public interval from zero to multiplicity. If k
is total absolute error, then 2s² E k ≤ V + s⁵u.

Now discard the row forecasts, keeping only counts. By the
[symmetric copy construction](../repair/COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies)
on the sum of ranks, we have an ordinary matroid on V copies. The
winning copies of each key form a prefix of length equal to its total
wins. Predict prefixes of the clipped lengths. Their symmetric difference
from truth has size exactly k. Once we recover the exact counts we
can enumerate bases in the original rows with those totals. Every
such tuple has the same sum of key positions as the optimum, so each
row is optimal and uniqueness identifies the tuple.

Run **one** [repair square](../repair/SQUARE_REPAIR.md#four-corners) with fresh
independent coins per copy of rate 1/s. Pay the solver for all four
calls on their live grounds. Conditional on the prediction their
expected combined size is at most 2V/s + 2sk. Indeed the initial
sample and its two halves in the middle calls cost at most 2V/s.
On each restoration arrow the test for a copy is whether it wins
with itself present, regardless of its coin. Thus expected survivors
equal s times expected sampled winners on that side. These winners
number at most the final false negatives for an outsider restoration,
or the final false positives for a reversed-dual row restoration.
There are two arrows of each kind. Adding the sampled rows' cost
and using the error bound proves (2).

To implement each filter on keys, a missing copy outside the span of
the source basis passes for free. Otherwise test whether any element
of its fundamental support is later. Handle same-key ties publicly,
then batch the remaining tests as maxima with the tested key guessed
largest. There are at most V tests, so [sparse maxima](SPARSE_MAXIMA.md)
gives the claimed overhead. Reverse both key order and tie order in
the dual. Already sampled copies have known status. All filtering
precedes any extra fixings in that corner.

## From incidence count to rank

Thin by independent fair coins per **key**, shared across rows. Repeat
on the restriction until at most one key remains, solved for free.
On the way back up, for each row keep the sampled winners and the
missing keys that would win if restored individually. These include
all winners. Conditional on the level-j parent, the expected total
number V_j retained is at most 2R by the same coin identity. Here
we need a key to occur only once within a row. The filter above has
at most V_j incorrect guesses even when there were arbitrarily many
tests. Use the retained rows for the solve at this level.

At levels j < h (root j = 0), just pay V_j. At j ≥ h apply (2) with
s_j = s 2^⌊(j−h)/8⌋. Condition on the filtered batch and use fresh
coins. If u_j keys were available, E u_j ≤ n/2^j, counting stopped
levels as zero. The two sums of 4 E V_j/s_j and s_j⁴ E u_j are
O(R/s) and O(s⁴ n/2^h) by geometric summation. This proves the bill.

For both filtering and compression the expected comparison overhead
per level is at most a constant times

    (n/2^j) log₂(2 + 2R 2^j/n)

by concavity and monotonicity of u log₂(2 + v/u) in the pair (u,v)
(the perspective of log, extended by zero at u = 0). Sum using
log₂(2 + t 2^j) ≤ j + log₂(2 + t). This proves (1).

## A portfolio of one-sided certificates

In the [short explanation criterion](../projections/SHORT_RELEASE.md) on two bases
of size q, replace the single reference by a publicly constructed
list of matroids N_i on subsets of the 2q labels, each with a reference
basis B_i. Require that each local optimum is contained in the global
one, for example by contracting arbitrary subsets and taking the free
answers. Require Σ |B_i| ≤ C₀ q pointwise and expected O(q) comparisons
to construct the list. The list can depend on previous comparisons.

For analysis choose hidden X_i ⊆ B_i. In each N_i contract B_i − X_i
and call the resulting free optimum G_i. Suppose

* E Σ |X_i| ≥ δq and E Σ_i Σ_{y in G_i} d_{iy} ≤ Cq, using the same
  shortest explanation lengths as before,
* each label occurs in at most b of the G_i, pointwise.

All parameters are fixed constants with δ positive. If such lists
exist on every two-base input, arbitrary matroid optimisation takes
expected linear comparisons.

Indeed, at rate p release sampled rows in every reference. The
training problems have expected total rank at most p C₀ q. Apply (1)
with h = ⌈log₂(1/p)⌉, s = 1. The expected recursive bill is at most
C₁ p(h+1)q for a constant depending only on C₀. All one-row extensions
use O(q) cocircuit minima together, hence linear expected overhead
by [set extrema](../../THEORY.md#verification-and-sampling). Return their
union with the training answers. Write W for its expected size
conditional on the list and order.

In the single-reference coin proof keep the indicator for y being
reported **in its own row problem**. Sum only over y in G_i with
d_{iy} ≤ D. Each reported label is charged at most b times, even
if all the actual reports are identical. Thus

    p Σ |X_i| ≤ p D b W + #{(i,y) : y in G_i and d_{iy} > D}.

Use the [same rate mixture](../projections/SHORT_RELEASE.md) with K a sufficiently
large power of two. Explicitly D_j = 2^j, p_j = 1/(K(j+1)D_j),
j ≥ log₂ K, b_j = 1+⌊log₂(j+1)⌋. Weight each scale by D_j/((j+1)b_j).
Up to a fixed endpoint J write A = Σ 1/((j+1)b_j). The unnormalised
expected gain is at least (δ A − 2KC)/b by summing the geometric
tails for each price. The bill is at most 4C₁ A/K since h ≤ 3j.
Choose K ≥ 24bC₁/δ and then J with δ A ≥ 4KC. This pays less than
half the gain. Normalisation leaves a constant fraction of q in
expected gain. The [pass argument](../projections/SHORT_RELEASE.md#paying-the-full-bill)
now applies unchanged. Existence of these lists remains open.

[Lean](../../LinearMatroid/RowSketch.lean) checks the scalar second moment,
absolute error inequality and bill arithmetic. The matroid reduction,
thinning and portfolio are written proofs. The [finite test](../../scripts/check_row_sketch.py)
enumerates both sets of masks for small overlapping batches, using
direct rank tests in place of batched comparisons.
