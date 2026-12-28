# Read the interface bits instead of listing the item types

[Certifying winners from a nearby exchange graph](INTERFACE_CORNERS.md)
gives deterministic linear comparisons for arbitrary matroids within
bounded rank error of a bounded-interface submodular table tree.
The two optimal bases may be disjoint.

[Large local matroids on a tree](PORT_TREE.md) give an
O(n (A + log₂(d+2))) comparison bound for local solver rate A
and at most d incident bits. This handles long chains of slot
substitutions without charging the forwarding volume.

In the [submodular table model](TABLE_RANK.md) let k vary with n.
There is a deterministic algorithm for a minimum basis using

    O(n log₂(k+2))

weight comparisons with an absolute constant. The earlier type
enumeration gave O(n·2^(3k)). We use synthetic labels to read the
bits of a minimiser at intervals. Different bits may be read in
different minimisers. The direction of monotonicity makes that safe.

This counts comparisons alone. Explicit tables can still take
exponential space. Use single-label input vertices, or sorted lists
of length at most B below. For an arbitrary known sorted list of
greater length the stated algorithm would need a separate size
argument.

## Preliminaries

Use the rank, dual, minor and compression operations of the
[table theorem](TABLE_RANK.md). Orient the rank r to be at least
n/2. All costs are integers. At a prefix, the objective on all
interface bits is the sum of the local tables. Its minimisers are
closed under union, so there is a greatest one.

Two facts will be used repeatedly.

1. A label with nonincreasing increment bit h wins exactly when
   h is one at the greatest minimiser just before it. Indeed all
   other minimisers then also receive one, and all nonminimisers
   already have slack at least one.
2. If G−F is nonincreasing in the bits and F,G are submodular,
   every minimiser x of F is contained in the greatest minimiser
   y of G. Submodularity gives F(x ∪ y) ≤ F(y) because
   F(x ∩ y) ≥ F(x). Hence G(x ∪ y) ≤ G(y). In particular the
   greatest minimisers **grow** along a prefix scan. This also
   holds in the sample below.

## Sample with artificial queries

Set d = max(1,3k), K = 32768, t = K d³, B = K t d².
Sort directly for n ≤ B. Otherwise compress into m ≤ 6n/B pieces
with at most 3B sorted labels and d incident bits each, as before.
A piece table is C(s,p), where p is its local prefix length. Denote
its successive increment functions by h_i(s).

Divide each local order into consecutive chunks of length t, allowing
a short last chunk. For a chunk I of length l write

    A_I(s) = ∑_{i in I} h_i(s).

Place the following synthetic sample labels at the **last key** of I,
in the order listed.

* One probe per incident bit j, with increment 1−s_j.
* For j = 1,...,floor(l/8), a threshold label with increment
  [A_I(s) ≥ 8j].

Thus the sample is a tree of the same shape on new local lists.
The initial table value of a piece is

    floor(C(s,0)/8) − 32t |s|².

Add the specified increments successively. The sample uses only the
old comparison oracle. Synthetic labels at the same key are ordered
by their public indices. Comparing different keys takes at most one
original comparison even through further recursive substitutions.

## Validity and bias

Compare corresponding prefixes, mapping an original prefix to all
synthetic labels whose keys are in it. Also allow any intermediate
sample prefix inside a synthetic batch, matching it to the original
prefix immediately before that batch's key. In each piece we have

    C'(s,u) = C(s,p)/8 − 32t |s|² + e(s),      |e(s)| ≤ 8t.

Indeed at most 3B/t = 3Kd² chunks are needed. Each completed chunk
has rounding error below one on the threshold count and at most d
probe contributions. One incomplete chunk costs at most t/8+d,
since each of its two threshold totals is in [0,t/8]. Include one
unit for rounding the initial cost. This gives the stated bound.
Every local sample prefix occurs in such a comparison.

At fixed u the negative square gives at least 64t submodularity
slack for incomparable sets, enough to absorb four errors. For
comparable sets the inequality is an identity. Every synthetic
increment is a nonincreasing bit, so the tables are jointly
submodular. Each local sample length is at most 3B/8 + 3Kd³ ≤ B.

Moreover the difference from the original scaled cost is decreasing
under inclusion, since a unit increase in population drops the bias
by at least 32t. Fact 2 applies to each aligned pair of global
objectives, including midway through a batch.

## Why the probes suffice

Solve the sample recursively. Form a vector z_I by putting a one at
each **losing** probe in the batch for I. By fact 1 it reads exactly
the corresponding bit of the greatest sample minimiser immediately
before that probe. Mark every original i in I for which h_i(z_I)=1.

For every i in I the projected greatest original minimiser just
before i is contained in z_I. Indeed the original minimiser grows
up to the prefix just before the last key of I. That prefix is
dominated by the sample state at each probe by the bias argument.
Taking one coordinate at a time proves containment. Thus **every
mark is a true winner**. It matters that the probes are at the end
of I, since other pieces can change the minimiser between its keys.

Conversely z_I is contained in the projected greatest sample state
at every threshold test in this batch, because those tests come
after all the probes. A winning threshold j therefore implies
A_I(z_I) ≥ 8j. The largest winning index is at least the number
of winning threshold labels. So each chunk marks at least eight
times its count of winning thresholds. No stability of the
minimiser within the batch is assumed.

## Cost

Let P be the number of probes, s the sample size, b the sample
rank and a the number marked. Put H = 40td². The preceding bounds
and the full and empty objective comparisons give

    P ≤ 3tm,       s ≤ n/8 + P,
    r ≤ 8b + 16Hm,       a ≥ 8(b−P).

For the rank inequality each minimum differs from the original
scaled minimum by at most Hm. Contract the marks in the original
oriented problem and solve the residual recursively. The two calls
together have size at most

    s+n−a ≤ 5n/8 + 9P + 16Hm
          ≤ 5n/8 + (27t + 640td²)·6n/B
          < 4n/5.

Induction proves correctness. The disjoint local sorts use
O(n log(B+1)) comparisons, giving the claimed bound by geometric
summation since B = K²d⁵. No comparisons are needed to evaluate the
increment functions at the recovered bit vectors.

## Consequences

**Many heaps.** For l bins with adjacent transfers as in the
[heap reduction](TABLE_RANK.md#any-fixed-number-of-heaps), a
requested cumulative answer takes O(n log(l+1)) comparisons.
All bins can be reported in O(n log²(l+1)). Solve for the middle
boundary, then split the range of requested boundaries in two.
Earlier cumulative answers are subsets of the middle winners, so
restrict those matroids to the winners. Later cumulative answers
contain the winners, so contract them in those matroids. The two
remaining label sets are disjoint. At each depth the total number
of labels is at most n, and there are O(log(l+1)) depths.

**Approximation.** The [multiscale repair theorem](../repair/SCALE_REPAIR.md)
now accepts surrogate matroids on the original labels with interface
width polynomial in the scale parameter b, given singleton input
lists. As in [capped merges](CAPPED_MERGE.md), it suffices to bound
the Hamming disagreement with the true basis by Cn/(log₂ b)^a for
all orders, with a > 1. All corresponding minors inherit that absolute
bound by putting contractions first and deletions last. The comparison
cost per surviving label is O(log(b+1)). The original table theorem
only directly allowed width about log log b at that cost.

**Limit.** A generic n-bit representation of arbitrary matroid rank
still gives O(n log n). The improvement is in the width dependence,
without a claim that all matroids have small interfaces.

[Lean](../../LinearMatroid/TableProbes.lean) checks the growth argument,
the coordinatewise sandwich, both certification inequalities and
the size reduction under the stated budget. Table construction and
the recursive algorithm remain written proofs.
