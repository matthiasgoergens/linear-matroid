# One correction for an arbitrary matroid relaxation

[Ignoring small gaps](../ideals/IDEAL_GAP.md) allows a bounded residual error
on the active component after dropping all gaps up to a threshold.

Let M and R be matroids on the same finite labels with r_M ≤ r_R
pointwise. A **gap** is a set S with r_M(S) < r_R(S). Join two gaps
if one contains the other. Work in the comparison model, so even
enumerating all these components is free. Minimise with public tie
breaking.

**Theorem.** For any union U of gap components the function

    r_U(S) = r_M(S) if S belongs to U, and r_R(S) otherwise

is a matroid rank. Compute the unordered greedy basis H of R. If H
is a gap, solve just the matroid for its one component. Its optimum
is the exact answer for M. Otherwise return H.

Consequently, with a common bound A for solving R, the comparison
complexity of M is within **additive A in either direction** of the
maximum complexity among the individual corrections (zero for an
empty family). Indeed to solve an individual correction, compute H,
return H if the component is inactive and otherwise solve M. This
works for deterministic or worst-input expected costs, using fresh
coins. There is no factor for the number of components.

[Lean](../../LinearMatroid/GapComponents.lean) proves the rank construction
and equality of greedy answers using the rank axioms. It also checks
the converse construction from separated tests below. The component
identification, examples and comparison counts are written proofs.

## Why switching ranks works

Write f for the proposed rank. It vanishes at the empty set. Across
one inclusion step, either both endpoints are gaps of the same
component or at least one has identical ranks. So monotonicity and
unit increments hold. For A ⊆ B check

    f(B+x) + f(A) ≤ f(A+x) + f(B).

If both terms on the left equal M ranks use diminishing returns in
M. Otherwise one is strictly higher, hence an R choice at a gap.
Both sets on the right are comparable to that set, so both take
R ranks. Apply diminishing returns in R. This argument also works
for ordered polymatroid ranks with a common increment bound.

For any cheap prefix P with a gap put S = H ∩ P. Then

    r_M(S) ≤ r_M(P) < r_R(P) = r_R(S).

The R-independent set H contains the M-dependent set S, so H is
also a gap. Thus P, S, H are in one component. All prefix ranks of
the selected correction agree with M. Successive differences give
exactly the greedy winners. In fact this holds simultaneously for
every order giving the same H.

## The finest independent choices

The components are canonical in the following precise sense. Suppose
F and G are matroid ranks such that at every set their two values are
the two values of M and R, in either order. Then **F must choose the
same side throughout each gap component**, and G chooses the other.
So no finer partition permits arbitrary independent on/off choices.
This says nothing about allowing intermediate ranks or requiring
only one of the two complementary choices to be legal.

Indeed suppose A ⊆ B are gaps, F takes the lower rank at A and G
the lower rank at B. As long as r_R(A) < r_R(B), add an element of
B increasing R rank. The new set still has a gap by unit increments
of M. F cannot switch to R since that would raise F by at least two.
Thus G continues taking R ranks. On reaching R rank r_R(B) we have
a subset of B with G rank strictly above that of B, impossible.
Exchange the names F and G for the reverse case. Lean checks this
argument as `finest`, including existence of the augmenting element.

## Equivalent description on bases

Assume equal total rank r. Call an R basis bad if it is dependent in
M. Connect bad bases differing by one exchange. These components are
in bijection with gap components.

For each gap S consider all R bases saturating S, meaning they take
r_R(S) members of S. Each is connected to S via its intersection
with S by the calculation above. They are connected among themselves
by single exchanges since they are products of bases of R restricted
to S and of R contracted by S. Comparable gaps have a common saturating
basis by putting the smaller first, then the difference. A bad basis
saturates itself. Conversely adjacent bad bases have either a dependent
intersection or an independent intersection of size r−1. In the latter
case both added elements are M-spanned by the intersection so their
union has a gap. Either way they lie in the same gap component.

In particular we can add back **any whole components** of the bad
bases while retaining a matroid. A gap component may have many
different deficit values and exponentially many bases.

## Constructing examples in the other direction

Start with R and any collection of same-rank matroids Fᵢ whose bases
are R bases. Suppose no R basis rejected by one test is equal or
adjacent to a basis rejected by a different test. Then the common
bases form a matroid provided at least one exists.

To check exchange from common basis X towards common basis Y, fix
the departing label x. All candidates X−x+y that are R bases are
mutually adjacent or equal. If one fails test i, use exchange in
Fᵢ to get a candidate passing i. No other test can reject it.
Otherwise ordinary R exchange works. This proves the axiom.

If the R optimum fails i, solve only Fᵢ. Its answer must pass all
other tests. Indeed it differs from the R optimum and has an improving
R neighbour, which must fail i. Separation rules out failure of any
other test at the answer. This is the general form of the
[two crossing families](../heaps/SLOT_PAIR.md) argument. There, two simultaneous
failures even at adjacent bases are impossible by the unit slack.

## Exponentially many overlapping choices

Here is a comparison algorithm where the active correction can
itself be a smaller arbitrary matroid optimisation problem. Take
32m labels in 16m pairs and let R be uniform of rank r = 16m.
Choose centres Aᵢ, one label from each pair, at pairwise Hamming
distance at least 2m. We may fix their first choice and still have
exponentially many centres. Greedy packing on the remaining 16m−1
bits discards at most Σ_{j≤2m} binom(16m,j) ≤ 2^{2m}(3/2)^{16m}
words per choice, by weighting the binomial expansion at 1/2.

Split each centre into 15m padding labels and m data labels. Put any
matroid Kᵢ on the data. For test i require, for r-sets X,

    |X ∩ Aᵢ| ≤ 15m + r_{Kᵢ}(X ∩ dataᵢ).

This defines a matroid on the full ground. On the centre take Kᵢ
with padding loops and allow 15m extra independent labels by union
with a uniform matroid. Outside the centre add free labels and
truncate to r. Equivalently a centre subset is allowed exactly when
its nullity before the union is at most 15m. A basis exists since
the complement has size r.

Each failure uses at least 15m+1 labels from its centre. Two failures
at equal or adjacent bases would require at least 14m+1 common
centre labels by counting inside their union of size at most 16m+1.
The code allows at most 14m. The common family is nonempty, for
example take both labels in half the pairs and neither in the rest.

**Algorithm.** Select the cheapest r. If it fails i, solve Kᵢ on
the m data labels. Keep these data winners, promote the cheapest
15m remaining centre labels, add all exterior labels and select
the cheapest r from this pool. Promotion works because along a
prefix the nullity goes up by one precisely at each old rejection.
The enlarged matroid accepts the first 15m rejections in addition
to every old winner. Truncation then takes the cheapest r winners.

This gives T(32m) ≤ O(32m) + maxᵢ T(Kᵢ), with one recursive call.
The construction can be nested to arbitrary depth with linear total
comparisons given uniformly linear terminal solvers. The code and
the tests may be huge. The bound excludes accessing that structure.

Each Kᵢ really occurs as a minor. On Aᵢ all other tests are vacuous
even on subsets, since they meet Aᵢ in at most 14m labels. Every allowed
subset extends to a basis of the centre in Fᵢ, which contains at
least 15m labels there. Extend this basis
in Fᵢ. Every other centre then contributes at most 14m + m labels,
so this extension passes all tests. Contract the 15m padding labels
in the restriction to recover Kᵢ.

### Why a fixed list of tree tests can be expensive

Take even m and let each Kᵢ consist of parallel pairs of data labels.
Include the common first choice in every padding set. For each centre
the padding together with one data pair is a circuit of rank 15m+1.
Any two such circuits from different centres intersect and their union
has larger rank. Indeed the second contributes an exterior label to
the first. Add it to a basis of the first circuit, retaining independence
in Fᵢ and extending to a common basis by first completing a basis
of the centre as above (there is room for one exterior label).

A laminar relaxation preserving a circuit must contain an enclosing
quota of its exact rank, since no proper subset can violate a quota.
Two such enclosing nodes must nest, impossible for these two circuits.
So a fixed [laminar circuit cover](CIRCUIT_FOREST.md) needs exponentially
many families even though a single adaptive correction takes deterministic
linear comparisons. This is a lower bound only for that fixed cover.

## Limit

For a given M the gap graph can be connected even when R is uniform.
Then the one active correction is M itself. A general algorithm still
needs a way to choose cheap relaxations making actual progress, or to
exploit information learned inside a single component.
