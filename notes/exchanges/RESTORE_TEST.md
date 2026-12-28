# Setting matched pairs aside without a common basis

[Making the last competitor lose](LATE_SUPPORT.md) bounds every masked
test on arbitrary exchange graphs. When one reversed graph is a
matching, bounded average late competition gives linear matching loss.

The [mixed-basis test](MIXED_TESTS.md) switches whole columns when
their local optimum is exactly the intended one. Here we can set
aside **any** collection of pairs, even if the proposed replacement
is dependent. We pay for a cover of the reversed exchanges crossing
the split. A second, test-specific set can block unwanted paths.

In particular, when both surviving reversed graphs are matchings,
we can ignore all the good pairs for free when tracing dependencies.
When only the G graph is a matching, we can still ignore every
column containing only good pairs at a total additional cost of at
most one rank budget per test.

## Setup and result

Use the [pair reduction](PAIR_BUDGET.md). We have s pairs (bᵢ,yᵢ)
in U, with s = d−t and t ≤ k. Write X for the b labels, Y for
the y labels and use subscripts for sets of indices. The two
fixings A and B have rank s. X wins in A under P, and Y wins
in B under Q. Under any common order their greedy answers are
contained in the answer of the common restriction R. Thus each
has at most w = r(R)−s ≤ t winners absent from the other.

Columns are components of the reversed H graph on U. A bad pair
has endpoints in different columns. Draw j → i whenever j ≠ i and
bⱼ is in the fundamental support of yᵢ at X in A. These arcs
satisfy Q(bⱼ) < Q(yᵢ) and P(bⱼ) < P(yᵢ). In particular this
dependency graph is acyclic.

Set aside indices J and let I be the rest. Define

* c as the minimum vertex cover size of reversed H edges crossing
  between the J and I pairs,
* e as the number of Y_J winners under P in B after contracting
  Y_I and restricting to the J pairs.

Colour the columns red or blue. Let S consist of bad indices in I
with b red and y blue. Among I − S choose W meeting every directed
path from i in S to j in S with

    P(yⱼ) < P(bᵢ)

and all internal vertices in I − S. Only paths in the induced graph
on I count. Such a path has an internal vertex since a single arc
respects P. Let z be a uniform bound on |W| over the colourings.
The choice of W may depend on the colouring.

**Theorem.** Every test satisfies

    |S| ≤ w + c + e + |W|,           e ≤ w + c.

Consequently the number of bad pairs in I is at most
4(w+c+e+z) ≤ 8(w+c)+4z. One may replace z by the mean size of W.
Indeed independent fair colours select each bad pair with probability
1/4. Add the bad pairs in J and t for the total matching loss.

For example take J to be all good pairs. If c = O(k) and z = O(k)
the loss is O(k), even with unbounded dependency height. When both
surviving graphs have maximum degree one, each good pair is an isolated
reversed H edge. Then c = e = 0, so the bound is t + 4(w+z).
In general one can always take J to be the good pairs in columns
untouched by bad pairs, giving c = 0 and e ≤ w.

A useful contrapositive for two matchings is that if m bad pairs
remain, some colouring requires at least m/4 − w intermediate
indices to hit all its offending paths, **using bad pairs alone**.
A single shared obstruction cannot explain a large loss.

## Proof by restoring deleted labels

Write K = I − S. Use the following one order T on U in both fixings.

1. Put Y_K first.
2. Run P on the J and S pairs together.
3. Put X_K last.

The set we count is

    L = X_S ∪ Y_J ∪ Y_W.

**Lower bound in A.** Temporarily delete H' = Y_J ∪ Y_W. All X_S
win in the remaining order. To prove this we can even move X_J
and X_W to the front, since extra predecessors can only prevent
wins. We are left with a test on S after contracting

    X_J ∪ X_W ∪ Y_(K−W).

The remaining X_S is a basis. Indeed choosing one endpoint from
each pair gives a basis by triangularity. In a topological order
each yᵢ can replace bᵢ over the span of previous pairs.

For clarity, the fundamental support of a remaining yⱼ at X_S
can use only bⱼ and bᵢ connected to j by a directed path with
interior in K−W. Start by contracting X_J and X_W and deleting
their partners. To span yⱼ expand its original b support. For an
index h in K−W we can express bₕ in the closure of yₕ and its
strict predecessors by the fundamental circuit. Since yₕ is
contracted, continue expanding backwards until reaching S. Acyclicity
terminates the expansion, and the fundamental support is contained
in every spanning subset of the basis. By the choice of W every
resulting exchange respects P. This proves the required wins.

Restore H' at its positions in T. The number of winners in L cannot
decrease. All winners outside L after restoration were winners before
by diminishing returns, and the total number of winners cannot fall.
Thus A has at least |S| winners in L. This step lets us leave Y_J
in the scan even when X_J would be a poor choice in B.

**Upper bound in B.** Predict separately on J and I using the Y
basis and the [improving-cut theorem](IMPROVING_CUTS.md). Moving Y_K
earlier and X_K later can only remove improving exchanges, so the
same cover of size c works. The J prediction contributes precisely
e to L since the relative order there is still P.

In the I prediction every selected b loses. Its support uses only
Y_K, already present, and selected y labels. Each such selected y
is blue while the b is red, so their exchange cannot reverse in P
and the y is earlier. Hence the I contribution to L is at most |W|.
The true B answer contributes at most c extra winners, and the
A answer at most w more. This proves the first inequality.

Run the same two-block prediction in the original order P. Its J
answer still contains e members of Y_J. At most c are absent from
the B optimum, which itself has at most w y winners since A takes
all of X. This proves the second inequality.

## Verification scope

[Lean](../../LinearMatroid/RestoreTest.lean) proves restoration directly
from the rank axioms, combines it with the common-restriction bound
and a prediction error count in `test`, and verifies the fair-cut
count and final bound in `loss`. The support expansion, use of
improving cuts and mean-size variant above are written arguments.
The result controls disagreement matching. It does not by itself
construct a comparison algorithm for arbitrary matroids.
