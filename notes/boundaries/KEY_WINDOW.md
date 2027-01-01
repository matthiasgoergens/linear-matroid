# A constant window per unit of key multiplicity

[Approximate halving](../repair/HALF_COUNTS.md) would let us separate the ordinary preparation question from a rounding problem on dense inputs.

[Count bands](../repair/COUNT_BANDS.md) give the converse at δ = 1/2 for batches with one occurrence per key per row.

The [true-input radius](TRUE_WINDOW.md) was used with a window
growing with log* n. The [recursive proxy argument](../ideals/RUN_BATCH.md)
lets us keep the window **constant on ordinary inputs**. The price
is a preparation requirement also on inputs where many labels share
the same comparison key. Unlike a [fixed network](../lower-bounds/NETWORK_SHIFT.md),
the preparation can be fully adaptive.

Here is an equivalence for a strengthened version of the main
problem. Fix any 0 < δ ≤ 1/2. Use a known matroid on v labels with
m distinct keys, each used at least once, 1 ≤ m ≤ v. Each label's
key identity and the within-key tie breaks are public. Only the order
of the keys is unknown. Put

    x = v/m,    Φ = v/x^δ,    ε = 2^(−33),
    C = ⌈4^(1/δ)⌉,    k = ⌈100 C x⌉.

The following three claims are equivalent on all matroids, or on any
minor-closed class. Costs are worst-input expectations and unweighted
work is free.

1. Exact minimum basis takes O(Φ) key comparisons.
2. In O(Φ) comparisons reach expected **batch gain** at most
   εm/(200 C).
3. In O(Φ) comparisons reach expected **true-input radius** at window
   k at most εv/2.

In particular any one suffices for the original linear conjecture.
We do not know the converse from a bound on distinct-key instances
alone. For δ = 1/2 the allowed work is O(√(vm)). Smaller δ allows
the per-label saving to be an arbitrarily small fixed power of x.

## What the preparation must accomplish

Take the transitive order P of known label comparisons, lifting
the key comparisons to all their occurrences, including public
ties. The [batch gain](../packets/UNSORTED_ANCHORS.md#the-exact-worst-batch-from-a-fixed-order)
D maximises the number of new winners from one extension of P by
advancing labels with every subset of the moves legal. Extensions
may separate occurrences of a key. For the radius use the actual
strict label order. Add to P the precedence of every label before
the kth latest weak predecessor of y over y itself, for each y.
If fewer than k exist add nothing for y. The radius R counts the
maximum number of new winners over the actual basis in any extension
of this stronger order. The additions are for analysis only.

An exact algorithm forces D = 0. Indeed on any terminating transcript
of a correct deterministic tree all key orders consistent with it
give the same basis. Thus every feasible exchange of this basis is
oriented in P. Otherwise reverse the two incomparable keys in some
linear extension and improve the basis. This also fixes the optimum
on all label extensions. For an always correct randomised algorithm
discard the null set of coins failing on any of the finitely many
key orders. This proves 1 ⇒ 2. By the [batch inequality](TRUE_WINDOW.md#relation-to-the-old-batch-bound)
R ≤ (k−1)D, giving 2 ⇒ 3.

A concrete sufficient test for 3 is to retain just the feasible
exchanges b → y at the true optimum where b is not a known predecessor
and fewer than k weak predecessors of y lie strictly after b.
It is enough for these edges to have expected maximum matching size
≤ εv/2 by the feasible inversion matching. The algorithm need not
know any of these edges or identify the exceptional labels.

## Close the recursion

For 3 ⇒ 1 sort the keys if m < 4C. Otherwise run the preparation,
then sample l = floor(m/(2C)) labels uniformly without replacement.
Use the latest sampled weak predecessor as each label's proxy key,
defaulting to bottom and breaking ties by a public extension of P.
The [radius estimate](TRUE_WINDOW.md#proof) gives at most

    𝔼 R + v exp(−lk/v) ≤ εv/2 + v exp(−25) ≤ εv

expected missed winners, since l ≥ m/(4C). The sample is fresh.
Solve the proxy **exactly by recursion**. There are at most l+1 ≤ m/C
proxy keys even counting bottom. A sampled label used as a key has
a public within-key index, so a proxy comparison takes at most one
original comparison. The proxy has potential at most Φ/C^δ ≤ Φ/4.

Apply [square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
to this prediction with both rates 1/65536. As in the
[public graph calculation](../ideals/RUN_BATCH.md#a-general-test-with-a-public-graph),
its four recursive minors in the original keys have total expected
volume at most v/16384. For a repair child of size zv the potential
ratio is at most z^(1−δ) ≤ √z since key count cannot increase.
By Cauchy–Schwarz and concavity, expected total repair potential
is at most 2Φ/128. This leaves strict geometric slack.

Preparation and all remaining local work fit O(Φ). Batched set maxima
for proxies and repair filters use O(m log₂(2+x)) expected comparisons,
which fits because Φ/m = x^(1−δ). The cost estimates condition on
the mathematical answers to earlier calls. With fresh randomness
the resulting tree has finite expected total potential and hence is
finite almost surely. Induction proves correctness, independently of
the quality of the predictions.

This route asks for a small constant fraction of **keys** in the
batch test or of **labels** in the radius test. Replacing keys by
labels in the former loses the factor x in the radius inequality.
Conversely a preparation that charges v at every proxy call has
no geometric cost saving as the number of keys shrinks.
