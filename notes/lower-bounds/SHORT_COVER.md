# Predicting from short proofs without finding them

[Coloured thresholds](COLOUR_THRESHOLDS.md) detect all certificates of any fixed length in expected O(n log log(4+n)) comparisons.

**Update.** [Pooling across queries](CHAIN_CLAIMS.md) overcomes
the single-target obstruction for any fixed number of chains per
query, even when different targets use different chains.

Minimise in a strict order. Only comparisons cost anything. A label may
have a short proof on the actual input even though it has long proofs
on other inputs. We want to be right on all the easy labels, without
being told which they are. [Searching for the proofs](PAIR_CERT.md)
can require solving arbitrary hypergraph threshold problems.

Here is a sufficient condition and a limitation. The condition is on
how opposite proofs contradict one another. It can be tested without
further comparisons. A [two-chain example](#one-bit-between-two-chains)
shows why one cannot simply omit it from this approach.

## One batch of tests

For each label x specify two families L and W of lists of Boolean
tests. A test is a comparison, or a comparison of a label with a
specified set minimum or maximum. All families can depend on a common
preliminary transcript P. All choices below precede the new tests.

* A loss claim a asks for all its tests to be true.
* A win claim b asks for all its tests to be false.
* Every opposite pair a,b shares a test and has total length at most d.

**Theorem.** In one batch costing O(n(1+d)) expected comparisons on
every order, predict a bit for every label. Whenever any claim is
satisfied, the prediction agrees with it. There is no guarantee on
the other bits. We need neither the identity of a satisfied claim
nor a promise that one exists.

For each x start with all tests and remove tests as long as the
remaining H still meets every intersection a ∩ b. Predict loss if
some a has every test in a ∩ H true, and win otherwise. A satisfied
loss passes. A satisfied win blocks every loss. This works even for
empty families. It does not check whether a proof exists.

**Why H is small.** Each i in H has a private pair Aᵢ,Bᵢ whose
intersection meets H only at i, by minimality. Colour H independently
red or blue with fair coins. Mark i if Aᵢ within H is red and the
rest of Bᵢ within H is blue. This has probability at least 2⁻ᵈ.
If i and j are marked, Aᵢ meets Bⱼ inside H, and the meeting point
must be j since it is red. Thus every marked i contains all marked
indices in Aᵢ. There are at most d marks. Taking expectations gives

    |H| ≤ d 2^d.

The colouring is just a proof. Compute H by free structural work.
Ask for all the retained extrema together using the
[set maxima bound](../../THEORY.md#verification-and-sampling) on at most
n d 2^d sets. **Include the comparison label in the set** so that the
identity of the extremum gives the bit. For instance x below max S
means the maximum of S plus x is not x. Remove x from S first when
needed, handling trivial tests directly. This avoids paying a further
comparison for every test. The requests are fixed in advance, though
the shared extrema algorithm itself can be adaptive.

## Application to arbitrary partial orders

Use the [redirection formula](REDIRECT.md). For each live x list
every feasible short loss star T (all y in T cheaper than x suffice)
and every feasible short win star U (all z in U dearer than x suffice).
These can use different length limits a,b. Drop forced literals.
For each opposite pair there is some z in U and y in T with

    z ≤_P y.                                                   (1)

Otherwise put the forced predecessors of x and the downsets of T
first, followed by x. Feasibility ensures x is outside that ideal
and U misses it, contradicting the two claims.

A pitfall is to compare x to all of T and charge a failed trial to
one fewer unknown test in every surviving U. From z ≤ y and x < y
nothing follows about x versus z. We need a test whose required answers
are opposite for the two claims.

For each x cover enough of relation (1) by rectangles Z × Y contained
in it that every opposite pair hits some rectangle, meaning U meets
Z and T meets Y. The cover may differ at every x. Use one test per
rectangle,

    max Z < x.

Every T forces true on all rectangles touched on the Y side. Every U
forces false on all rectangles touched on the Z side. These are the
lists in the theorem. It suffices that the **total number of rectangles
touched by each opposite pair**, counting both lists, be at most d.
For example if each endpoint belongs to at most k rectangles per side,
take d = k(a+b). Empty P permits k=1 via singleton diagonals. Even
a complete bipartite layer of known inequalities takes one rectangle.

The resulting prediction is correct on every label with an actual
certificate within its directional limit. In particular it handles
arbitrary certifying comparisons by redirection. Labels with only
one family can simply be assigned that outcome. If the claims cover
every input then the answer is exact. If h labels lack short proofs,
the symmetric difference is at most h. [Shared-sample repair](../repair/SQUARE_REPAIR.md)
gives an exact bound, in addition to obtaining P, of

    O(n(1+d) + h log n (1 + log log n))

in expectation for n ≥ 2. With a fresh expected linear preparation
on every minor, bounded d and expected h ≤ n/24 suffice for exact
expected linear optimisation. The hard part is obtaining such a
preparation. We have no proof that it always exists.

## One bit between two chains

Here even **every** completion has a certificate of length at most
two for the target. Yet learning its bit by adaptive set extrema
requires Θ(log m) queries in the worst case. This is a binary graphic
matroid, a direct edge x between two terminals together with m
internally disjoint two-edge paths (aᵢ,bᵢ), indexed from zero.
The two known chains order the a's by increasing index and the b's
by decreasing index. Greedy rejects x iff some whole path is cheaper.

A rejection has the two edges of that path as proof. For acceptance
let j be the number of cheaper a's. Then aⱼ and bⱼ₋₁ are dearer
where present. The two comparisons rule out every path by the chains.
Binary search for j and one b test suffice.

For the lower bound take shifts k = 0,…,2m with weights

    x = 0,     aᵢ = 8i + 2 − 4k,     bᵢ = 4k − 8i − 5.

Residues modulo four separate the groups. Path i is cheaper exactly
at k = 2i+1. Thus the bit alternates. For any fixed set, each chain
supplies at most one candidate for the minimum. Together with x
there are at most three candidates. Each wins on an interval because
its comparisons are affine inequalities in k. The same holds for
maxima. A batch of s queries therefore adds at most 2s breakpoints
inside any current interval. After q adaptive batches of width s,

    (2s+1)^q ≥ 2m+1

is necessary for exactness. Even with randomness and error at most
ε < 1/2 on each shift, the right side can only drop to
(1−2ε)(2m+1) for a fixed budget. Under uniform shifts an interval of
length l contributes at most (l+1)/2 correct answers for any constant
guess. Sum over leaves and average over coins.

**The dependence on d can be tight for one batch.** The bound forces
Ω(m) extrema tests in a single batch for this bit. Thus the compression
theorem forces d = Ω(log m) for covers of all these proofs by labelled
set-extremum tests. Conversely split each chain recursively into halves.
Use the earlier half times the later half at every split and singleton
diagonals at the leaves. This covers (1) with O(log m) rectangles per
endpoint, hence d = O(log m).

This is a per-target obstruction. It gives no superlinear comparison
lower bound for the full basis. In fact one can merge the two chains
and insert x with linear comparisons. Pooling work across targets
matters even when proofs are very short.

## Verification

[ShortCover.lean](../../LinearMatroid/ShortCover.lean) proves the colouring
count, extraction of the small batch from arbitrary cross-intersecting
lists, and both prediction implications. [ChainBit.lean](../../LinearMatroid/ChainBit.lean)
proves the two chain certificates at the displayed shifts, alternation,
the affine interval fact and the depth bound for interval partitions.
The translation to graphic matroids, counting breakpoints, bounded
error, rectangles, and application of the extrema and repair algorithms
are mathematical arguments.
