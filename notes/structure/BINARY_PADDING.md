# Large circuits, large cocircuits and expanding cuts can coexist with many thresholds

[Binary staircase approximation](LINE_STAIRCASE.md) requires
rank error of order at least √n. At this scale even triangular
matrices with every transversal a basis capture arbitrary binary
matroid optimisation.

Here is a negative answer to the three-way test suggested in
[Claude's notes](https://github.com/matthiasgoergens/linear-matroid/blob/wild-labels/FOR_CODEX.md).
Can one always peel small circuits or cocircuits, find a sparse
separation, or settle most labels by a few quantile cells followed
by exchange certificates?

**Theorem.** There are binary matroids on N labels, partitioned
into two bases, with all the following properties.

* Every cut of smaller side m has λ ≥ m/64.
* Girth and cogirth are Ω(√N/log N).
* For one order, **every** partition into c consecutive cells,
  followed by greedy in cell order with ties by label ID, leaves
  at least N − O(√N) − 2(c−1) labels incident to improving exchanges.
  This includes partitions chosen with full knowledge of the order.

One can also get linear girth and cogirth at the price of replacing
O(√N) by an arbitrarily small fixed fraction of N. The obstruction
is to a particular certificate. In fact the improving graph here
is a matching, so the [exchange boundary solver](../exchanges/EXCHANGE_BOUNDARY.md)
already succeeds in expected linear comparisons.

## Build a staircase in a triangular matrix

Use t core pairs, k = ceil(√t) padding pairs, r = t+k and N = 2r.
Work over the binary field in basis coordinates [I | A]. Call
identity labels rows and the others columns. Label IDs in order are

    k padding rows, t core rows, t core columns, k padding columns.

The core square of A is upper triangular with ones on its diagonal.
All strictly upper entries and **all** entries meeting the padding
are independent fair bits. The true order starts with the padding
rows, then has core pairs in increasing index, column xᵢ immediately
before row bᵢ, and ends with the padding columns.

After the first k labels, contract the padding rows. Each xᵢ differs
from bᵢ by a combination of earlier rows. Thus the true optimum takes
every xᵢ. For the cell reference, padding rows still come first and
padding columns last. Each completed prefix of pairs spans precisely
the corresponding initial coordinates after contraction. Within a
cell there may first be a row whose mate was taken in the previous
cell. It loses. Then all intact rows win, even if the cell ends with
an unmatched column. All intact columns lose and that unmatched
column wins. This proves by induction that the reference takes the
row on every intact pair and the column on every split pair.

In the full reference coordinates each omitted mate has fundamental
support contained in its own representative, earlier representatives
and padding rows, with coefficient one on its representative.
Only that representative can be more expensive. Padding columns
are last. Thus the improving edges are **exactly** the intact pairs.
At most c−1 pairs are split.

## Why all cuts expand

For a side with row set R and column set C, eliminating the identity
columns in each restriction gives

    λ = rank A[R, Cᶜ] + rank A[Rᶜ, C].

Fix the smaller side of size m. First let 1 ≤ m ≤ k/(16 log₂ N).
The first rectangle contains all its rows against at least k−m
external padding columns. A union bound over nonzero row combinations
gives failure of full row rank with probability ≤ 2^(2m−k).
For the second rectangle apply the transposed argument. Summing
over at most N^m choices per size gives o(1) failure probability.
Thus λ = m simultaneously on these cuts. Each such side is independent
and coindependent since λ is bounded above by both its rank and
dual rank. This gives the claimed distances.

For larger m we have m/log N tending to infinity uniformly.
We show that either λ ≥ m/8 deterministically or a crossing
rectangle contains a square of independent bits of side
h = ceil(m/8), chosen without inspecting the bits.

1. If at least m/8 core pairs are split, separate them by orientation.
   In each crossing rectangle the split indices of that orientation
   give a triangular minor with unit diagonal. Their ranks add.
2. If at least m/8 padding rows lie inside, at least m/8 columns
   are outside since m ≤ r. Use their rectangle. The transpose
   handles padding columns inside.
3. Otherwise there are at least m/4 whole core pairs inside and
   at least m/4 outside, using k ≤ r/8. In each set we can take at
   least h indices, one group strictly earlier than the other.
   Indeed cut at the h-th inside index. If fewer than h outside
   indices follow it, use h earlier outside indices and the last
   h inside indices. Take earlier rows against later columns.
   These entries are strictly upper triangular.

Rank at most d = floor(h/4) in a random h-square has probability
at most 2^(2hd−h²) ≤ 2^(−h²/2), by counting products of two
rectangular factors. The sum over cuts is bounded by the sum of
N^m 2^(−m²/128) in this size range, hence o(1). This proves expansion
with room in the constant.

For the stronger distance version take k = ceil(εt) for fixed
0 < ε < 1/8. In the small-cut estimate replace N^m by
(eN/m)^m. Choose a fixed small δ > 0 with
δ log₂(e/δ)+2δ < k/(2N) uniformly for large t. This proves full
connectivity through size δN. Use the same large-cut proof above it.

Finally the core is invertible. Conditional on the other blocks the
Schur complement on the padding is uniform, hence invertible with
probability ∏_{j=1}^k (1−2^(−j)) ≥ 1/4 by bounding the product
from j=2 below by one minus the sum. So both bases and all cut
bounds can be obtained simultaneously. Exhaustive structural
search suffices if a deterministic example is desired.

## What information is missing?

Even changing the ID rule cannot make the cells alone informative
in general. Independently flip the true order within each pair.
The optimum records all t bits. Give a predictor the ordered list
of unordered cells, with no other weight information. Even an
omniscient encoder using up to c = o(N) cells has at most

    Σ_{j=0}^{c−1} binom(N−1,j) 2^j = 2^o(N)

messages. Once the cut positions are known, only split pairs can
change the message. Under uniform flips the chance of recovering
all but t/4 pair bits is exponentially small by the binary Hamming
ball bound, also for shared randomness by conditioning. This
statement excludes extra transcripts and pivot identities that
encode additional information. In contrast one comparison per
pair solves the promised family. The example suggests looking for
sparse **improving** graphs even with no sparse unweighted cut.

[Lean](../../LinearMatroid/BinaryPadding.lean) checks the cut case split,
separation counts, factor-count inequality and other arithmetic.
The random construction, rank arguments and information bound
are written proofs. [Tests](../../scripts/check_binary_padding.py) exhaust small
cuts and contiguous partitions and sample larger partitions.

## Exact optimisation reduces to linear girth and expanding cuts

There is a different use of the padding, with **any prescribed**
square invertible binary core in place of the triangular matrix.
The conclusion about cells no longer applies. For any fixed padding
ratio 0 < ε ≤ 1 take k = ceil(εt). With positive probability we get
two bases, girth and cogirth Ω_ε(N), and λ ≥ Ω_ε(m) on every cut.

The small-cut proof up through δN and the Schur complement proof are
unchanged. On larger cuts we need only a random crossing rectangle
of both dimensions Ω_ε(N). Write P and Q for the padding rows and
padding columns. If at least k/2 of P are on one side and at least
k/2 of Q are opposite, use these. Otherwise both have majorities
on the same side. Opposite that side are at least δN labels, so
at least δN/2 have one type. Use the opposite padding type against
them. The square estimate now gives failure probability 2^(−Ω_ε(N²))
per cut, enough even for all 2^N cuts.

Supply the old labels in **any** order between the cheap padding
rows and expensive padding columns. Contracting the former recovers
the old coordinates, and the old rows span before the latter arrive.
Every comparison involving padding is answered for free. Thus an
exact solver for these expanding binary matroids would solve every
binary two-basis instance with constant overhead. The [two-basis
reduction](../projections/PARTIAL_STEP.md) stays binary since it uses minors, duals
and parallel copies. This proves equivalence for linear expected
comparisons on arbitrary binary matroids. For fixed ε small sizes
can be sorted directly. No random construction is needed at run
time since exhaustive search for a suitable completion is free.

There is a qualification for a **partial** solver. It must certify
more winners than the k cheap padding rows to transfer any progress.
For example a guaranteed fraction γ of the padded rank suffices
if k ≤ γt/2. Taking ε small only works if γ does not deteriorate
too quickly with the expansion parameters. Large girth by itself
certifies an initial segment by selection, and this guarantee may
be entirely consumed by the padding.
