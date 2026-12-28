# How much order is left between sampled winners?

The [row-specific link construction](ANCHOR_LINKS.md) asked for the
order of the nominees and the set of sampled winners below each one.
With a small change in the sampling rule, **the nominee order can
be dropped from the input** at expected linear comparison cost.

In fact, to recover just the nominee order we only need a good
estimate of the **number** of sampled winners below each nominee.
The identities can be far more expensive, even on two disjoint
bases where the projected answers themselves are easy.

## A random prefix of the rows

Let B be a basis of q rows. Minimise in a strict order. Let F(R)
be the free winners after contracting B − R. We only use that F
is increasing and |F(R)| = |R|. In particular the theorem works
for every such map into subsets of a fixed ordered set.

Take a random permutation of B. Independently pick t uniformly
from any fixed set of L positive or zero sizes between 0 and q.
Use its first t rows as R. Put C = F(R). For each unsampled row i
its nominee is the unique label in F(R+i) − C. Write Z for the
**distinct** nominees. In each gap g between consecutive elements
of C, including the exterior gaps, let d_g count the members of Z.

**Theorem.** For every integer b ≥ 1,

    E Σ_{g : d_g ≥ 4b} d_g ≤ 2q(q+1)/(bL).                     (1)

In particular, given the gap index of each nominee, comparison
sorting within the gaps takes expected O(q log₂(2+q/L)) comparisons.
The algorithm does not need the order or identities of C.

If we are given the actual predecessor sets in C instead, just
take their cardinalities. With integer guesses a_z for the gap
indices k_z = |{c ∈ C : c < z}|, the expected cost is at most

    O(q log₂(2+q/L) + E Σ_{z ∈ Z} log₂(1+|k_z−a_z|)).           (2)

Guesses can depend on previous comparisons. Encode the signed
differences by prefix codes, then encode the order in each gap
by a permutation index. This defines a subprobability on orders
of Z given the guesses. Use the [pointwise comparison graph
theorem](../entropy/STAR_ENTROPY.md) on the complete graph on Z.
Mix in a uniform order law with weight one half to give every
order positive mass. The code pays at most O(1) bits extra per
nominee besides the logarithmic errors and within-gap costs.

## Proof by splitting gaps

For analysis number the labels of F(B) from 1 to q in increasing
price order. Insert sentinels 0 and q+1. For a gap with endpoints
u and v, use its length s = v−u. The potential at scale b is

    Φ(C) = Σ_g min(s_g,b) ≤ q+1.

Inserting a nominee at distance a from the left endpoint raises
the potential by

    min(a,b) + min(s−a,b) − min(s,b) ≥ 0.

If the gap contains d ≥ 4b distinct nominees, at most 2b lie
within distance strictly less than b of either endpoint. Each
of the remaining d/2 or more gives an increase of b. Sum over
possible next **rows**. Repeated nominees only increase the sum.

At prefix length j < q, each of the q−j remaining rows is equally
likely to be next, and that move inserts exactly its nominee.
Writing D_j for the count on the left of (1) at that prefix,

    b D_j ≤ 2(q−j) E[Φ(C_next) − Φ(C) | prefix].

Sum the expectations over all prefix lengths, using the bound q
on the multiplier and telescoping. The full prefix has no nominees.
Restrict to the L allowed lengths by nonnegativity and divide by L.
This proves (1). The choice of lengths must be independent of the
permutation.

For the sorting cost, each of the first O(log₂(2+q/L)) binary
levels costs at most q. Above that scale sum (1) at doubling b,
giving a geometric tail of order q. This bounds the expected sum
of d_g ceil(log₂ d_g) over nonempty gaps.

## Using the theorem for short witnesses

In the [anchor construction](ANCHOR_LINKS.md), fix m > h and
q ≥ 4m. Draw one t uniformly between ceil(q/(2m)) and floor(q/m).
Use h+1 successive disjoint segments of length t of the same
random permutation as the pilots. Each marginal pilot has the
required law. The disjointness argument for covering every witness
of size at most h still applies. Solve bounded q directly.

The link list still has expected linear size for fixed h,m.
For the original last-prefix argument fix k disjoint nonempty
links of size at most h−1 before drawing the pilot. For independent
row coins of rate 1/(4m) the chance of containing none is at most

    (1−(4m)^(1−h))^k.

The independent sample has size at most t with probability at
least one half by Markov. Conditional on any such size, the miss
probability is at least that for a uniform t-set by nesting random
prefixes. So twice the displayed bound suffices for our pilot.
The same geometric summation applies.

Consequently, given each C, the labelled nominations and each
nominee's predecessor set in C, the extra comparisons needed
for the pair lists are expected O_{h,m}(q). Equal predecessor
sets are precisely the gaps that still need comparisons. The
algorithm uses no ordering inside C. We still have to pay for the training calls and for learning
enough about the predecessors.

## Only local identities are needed

Once we know the order of Z, we can avoid learning the whole
predecessor relation. Here is a second use of the count forecasts.
For i with nominee z, keep all eligible rows (those outside R
whose nominees are at least z). Form a bipartite graph between
these rows and C ∪ {z}. Join a row to a column if the column can
replace it in B. Treat a row occurring as a column as a parallel
copy on that side. Everything in this graph is known.

Ask whether c precedes z only for c in C within distance 2h−1
of i in this graph. Take the union over i. For four-row witnesses
the radius is seven.

Indeed the link test for J containing i, |J| ≤ h, contracts B − J
and uses the columns in C preceding z, together with z. The
fundamental graph on the remaining rows and columns is the induced
subgraph. Its components are direct summands, since every column
is spanned by the basis rows in its component and the union of all
these basis parts is independent. Whether i raises rank over the
columns depends only on its component. Each column there is
reachable by a simple alternating path using at most h rows.
Dropping the unqueried columns therefore preserves the test. This
preserves rank **differences**, even when individual ranks change.

For c in C collect the distinct requested nominees into a list
Z(c) sorted in the now known order. Binary search locates c among
them using O(log₂(2+|Z(c)|)) comparisons. With a guess for the
number below c, exponential search from that gap and then binary
search cost O(log₂(2+|error|)) instead. This needs one integer per
sampled label, in addition to the earlier integer per nominee in
(2). Neither forecast needs to be consistent with the other.
Thus bounded average logarithmic errors on these two tasks give
linear comparison overhead after obtaining C and the labelled
nominations. In particular Z(c) has size at most one in the
example below, even though the full relation is expensive.

## The missing identities can encode a large partition

Here is why even exact gap counts are insufficient for the full
predecessor-set request. Take an integer s tending to infinity,
q = 100s² and a direct sum of uniform matroids. Use one block of
rank 50s² and s blocks of rank 50s, all with twice their rank in
labels, each split into reference rows and outsiders. Put every
outsider before every row. Take m = 5 and one pilot as above.

In the large block designate s² outsiders as special. Make s
ordered batches of s special labels by a uniformly random balanced
assignment, with public order inside each batch. In the global
order put batch j just before all outsiders of small block j, for
j = 1,...,s. Finish with the remaining large-block outsiders and
the rows in fixed orders.

With probability tending to one the pilot contains more than s²
large-block rows and leaves at least one row unsampled in each
small block. Indeed the first count has mean at least 5s² and
variance at most q by nonpositive covariance of sampling without
replacement. The probability of sampling any whole small block
is at most s(1/5)^(50s).

Fix such a pilot. Each block contributes its first as many
outsiders as sampled rows, with the next outsider as the common
nominee of its unsampled rows. All special labels are in C.
The sets C, the labelled nominations, their order, and every
gap count are independent of the balanced assignment. Yet the
predecessor sets identify that assignment, since the small-block
nominees separate successive batches. There are

    (s²)! / (s!)^s

equiprobable assignments, requiring Ω(q log q) expected comparisons
by binary coding. The same lower bound holds on average over the
pilot. This is a lower bound on a proposed intermediate output.
For the optimal basis all outsiders win. In particular a direct
sum implementation could ignore all comparisons across blocks.

[Lean](../../LinearMatroid/NomineeGaps.lean) checks the gap split
inequality, the charge for a crowded gap with distinct positions,
and summation over every permutation from a local potential
inequality. The application to the release map, dyadic sum and
information bounds are written proofs. [Checks](../../scripts/check_nominee_gaps.py)
enumerate all prefix states on 66 binary inputs through rank nine.
[Link tests](../../scripts/check_link_peel.py) also compare local and
full decisions on all pilots on 90 small instances over three fields.
