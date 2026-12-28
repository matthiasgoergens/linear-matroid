# A linear-comparison criterion from bounded-depth linear circuits

There is an algebraic way around the nested brackets left by
[group forecasts](../prices/GROUP_FORECAST.md). Instead of learning the order
within every unresolved group, approximate the representation on a
large set of rows. A small collection of shared linear forms can
cost very few wrong winners even if it touches every row.

## Theorem

Fix positive integers C and h. On each nonempty ordinary minor of
a represented matroid, allow a preparation using expected O(n)
weight comparisons on every input of current size n. Close its
comparison transcript P transitively. Assume the following witness
exists after preparation.

* In some basis coordinates [I | A], write b for a basis row and x
  for an outsider column. There is a matrix D agreeing with A on
  **every entry where P does not certify b cheaper than x**. This
  includes the zeros. The other entries of D are unrestricted.
* The linear map v ↦ Dv has a linear circuit of depth at most h
  with at most Cn wires. Each gate is a weighted sum of its inputs
  over the same field. A wire counts once per use.

Then exact minimum-basis optimisation takes **expected O(n) weight
comparisons on every input**. The constant depends on C, h and the
preparation bound. As usual ties are broken consistently by label.
The preparation can be empty. In particular the result applies
when each minor has some such circuit for its full matrix.

The witness can be found by free structural search over a fixed finite
field, enumerating bases, representations, circuit topologies and
coefficients. One can work over any supplied effective field with
a supplied witness, or finite fields of unspecified size by dovetailing
on promised instances. No efficient RAM bound is claimed.

The hypothesis need only hold on ordinary minors. In the dual, use
the complemented basis, the matrix −Aᵀ and the reverse order. The
unspecified cells are transposed, and reversing a linear circuit
transposes its map by the path sum formula. Copy outputs to dedicated
sinks first and implement negation at the outputs if needed, increasing
depth and wire count by at most constant and linear amounts. We
absorb this in h and C. Thus we can always take at least n/2 rows.

## 1. A gap that can be as wide as needed

Unfold computations from an arbitrary list of output gates for h
levels. Repeated uses count repeatedly in this paragraph. For a
threshold d, walk downwards only at gates of fan-in at most d.
A root is bad if a first larger gate on any branch has fan-in
strictly below U(d).

**Gap lemma.** For every function U, depth h, starting value a ≥ 1
and integer k ≥ 1 there is a finite bound M, independent of the
circuit and root list. Some a ≤ d < M has at most a 1/k fraction
of bad roots. The same threshold works at every level.

At depth zero any d works. Inductively partition possible root
degrees into 2k consecutive bands (j,f(j)], starting at j = a
and starting each next band at the previous endpoint. For f(j)
use the inductive upper bound at depth h−1, starting value j+1
and denominator 2k(j+1). Require the inductive bound also to bound
U(d) for the chosen d. This is possible at depth zero too.
Thus f(j) > j. Use the last endpoint as M.

One band contains at most 1/(2k) of the roots. Charge all these
roots. Larger roots stop safely since U(d) ≤ f(j). Smaller roots
of degree at most j supply at most j times the original root count
as children. Use the inductive choice of d on this child list.
It charges at most another 1/(2k) of the original roots. This
proves the lemma, including the extra upper bound on U(d).

## 2. Replacing the selected rows

Use a = 1, k = 2 and

    d₀ = d^h,      F = 97^(d₀+1),      U(d) = 8 C F + d + 1.

At least n/4 rows are good. In their computations set every gate
of fan-in at least U(d) to zero. At most d₀ input occurrences
remain per good row. Keep the other rows of D unchanged. Call the
result S. Each changed row of D−S is a linear combination of the
original linear forms at the cut gates, by expanding up to the
first cut on each branch. Those gates are now counted **once**
in the original circuit. Hence

    r = rank(D−S) ≤ Cn/U(d) ≤ n/(8F).

The unbounded growth allowed in the gap lemma matters here.
Merely truncating fan-in at d gives the much worse rank bound
Cn/d, which need not pay for the sparse algorithm below.

Write G for the true optimum. For any prefix of the true order,
its rank in [I | A] equals the number of prefix basis labels plus
the rank of the submatrix on nonprefix rows and prefix outsiders.
Every cell there is specified. Hence [I | D] has exactly the same
greedy answer G. Project [I | D] and [I | S] modulo the image of
D−S. The projected matrices are identical and lose r ranks. Every
greedy winner in this common projection wins in both originals.
Thus at most r winners of [I | S] fail to belong to G. This is the
[ordered matrix argument](../layouts/ORDERED_MATRIX.md).

## 3. Extracting a noisy partial answer

Work in [I | S]. For each good row take its own basis label and
the at most d₀ outside labels with nonzero entry in the row.
These supports are fundamental cocircuits. Sort them separately
in O(n) comparisons since the gap bound is constant.

Starting with nothing suspended, in each of d₀+1 rounds nominate
the cheapest remaining label in each nonempty support. Let W
be the distinct nominees and H the previously suspended labels.
Suspend all W after the round. Choose the round maximising

    z = |W| − 96 |H|.

Write Hᵢ for the number suspended after i rounds. Since
Hᵢ₊₁ ≤ 97 Hᵢ + z and H₀ = 0, we have 96 Hⱼ + z ≤ 97ʲ z.
Every good row's own label is suspended by the end, as each
nonempty round removes at least one member of its support. Hence

    F z ≥ 24n.

Every nominee wins after deleting H from the sparse replacement.
The complement of its witnessing support is a hyperplane containing
all cheaper available elements. Restoring H can displace at most
|H| nominees, since every undeleted original winner survives a
deletion. The rank error then gives

    |W − G| ≤ |H| + r,
    |W| − 96 |W − G| ≥ z − 96r ≥ 12n/F.

All operations selecting W use the known replacement, without
testing which predictions were right. F is bounded above uniformly
by a constant depending only on C and h.

## 4. From scores to an exact answer

Follow [noisy partial answers](NOISY.md). Trim W to a maximal
independent subset in the actual matroid in the working polarity.
Every discarded unit of size can be charged to one of the wrong
labels because the correct subset is independent. The score with
coefficient 95 therefore does not decrease. Contract these guesses,
or delete them in the original matroid if using the dual. Repeat on
the residual ordinary minor. The number removed is at least a fixed
positive fraction at each step.

The lifted guesses give a basis. The number of misses is at most
the sum of the local errors, since every free winner after extra
contractions was already a winner, and complementary bases have
the same distance. Thus there are at most n/95 misses in total.
The expected work of the pass is linear by geometric summation.
Use this as a fresh predictor in [three-child repair](../repair/PREDICT.md).
The total expected child size is at most
(37/48 + 19/95)n = 233n/240. All calls are on minors or duals of
minors, so the exact Las Vegas comparison bill is linear.

## Consequences and limitations

* In a binary representation a depth-three grouped graph with a
  **unique path per required nonzero** and no path per required
  zero gives such a circuit, using unit coefficients. The weaker
  parity condition suffices. A Boolean union of overlapping paths
  does not generally compute the matrix over the binary field.
  The node-leaf links in [sibling order](../prices/SIBLING_ORDER.md) give
  unique paths at the supplied basis. That observation alone
  supplies the local step, with no promise about the other minors.
* A binary obstruction to a uniform linear bound must therefore
  have minors whose fundamental matrices require superlinear wire
  counts at any fixed depth even after choosing the basis freely.
  More precisely, for every fixed C and h, if comparison cost per
  label is unbounded over a family, the sizes of violating minors
  must be unbounded. Otherwise enlarge C to handle bounded sizes.
  The same reasoning applies after any uniform linear preparation,
  with the unspecified cells above.
* This is a sufficient condition. We have not shown that arbitrary
  represented matroids admit the required partial circuits. The
  theorem does not cover arbitrary nonrepresentable matroids.

[WireGap.lean](../../LinearMatroid/WireGap.lean) proves the uniform gap
lemma for arbitrary gate predecessor lists, the unfolded input
bound, visibility of expensive gates and the score arithmetic
using [Noisy.lean](../../LinearMatroid/Noisy.lean). The linear algebra,
circuit-to-matrix application and full algorithmic composition are
written proofs.

[Counting false span predictions](SPAN_GAP.md) replaces the field
by an arbitrary matroid extension and then dispenses with extensions
entirely via a rank test on the resulting rules.

[Hidden wires](HIDDEN_WIRES.md) removes the requirement to certify
the omitted comparisons. At a chosen reference basis, it suffices
that a circuit exists for the actual improving part of the matrix.
