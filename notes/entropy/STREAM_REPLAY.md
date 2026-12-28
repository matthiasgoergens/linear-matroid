# Charge each report to one of many dependent streams

[Hidden tiers](HIDDEN_TIERS.md) handles adversarial moves, erased samples and unknown per-label rates.

Let k lists of labels have individually uniform random orders.
Correlate their permutations arbitrarily. Interleave the lists
however you like, even after seeing all their orders. For every
matroid on the n labels, one can find the minimum basis in expected

    O(n L(k)) comparisons,       L(k) = ceil(H log₂²(2H)), H = 1 + log* k.

The constant is absolute. For lists numbered from 1 the bound is
also O(Σᵢ nᵢ L(i)), with nᵢ labels in list i. In particular it is
linear for bounded average L(i), regardless of the number of lists.
The tree can use the joint law and matroid, makes only comparisons
of individual weights and is correct on every strict order. All
other computations are free. Break ties publicly.

[One hidden sample](THIN_VIEW.md) gave linear comparisons for fixed
k. Here even the dependence on k is of the same order as in the
[known sorted lists bound](../prices/CHAIN_TIERS.md), though we are
never given the list orders. The ingredient is to assign a whole
[expiry group](GROUP_REPLAY.md) to one stream. Every stream has
its own sparse sample. We use the information in each sample
separately. The tuple of samples could disclose much more than
the sum of their individual information about the algorithm.

## Statement with different models on each stream

Let Π be the true order. A finite hidden variable Z specifies a
partition into streams and reference laws Qᵢ for their internal
orders. These can be different for every value z. For each stream
use a numeric realisation of Qᵢ by functions of independent sources,
each source read by at most rᵢ keys, rᵢ ≥ 1. No joint realisation
across streams is required. Put

    Dᵢ(z) = KL(law(Π restricted to stream i | Z=z) || Qᵢ).

Choose positive weights aᵢ summing to at most 1/4, separately for
each z. Give each label x a **public** integer dₓ ≥ 1 such that
whenever x belongs to stream i,

    dₓ ≥ rᵢ / aᵢ².

Then the expected comparison bound is

    O(Σₓ L(dₓ) + I(Π ; Z) + E_z Σᵢ aᵢ Dᵢ(z)).                (1)

Only Z and the stream-specific parameters are hidden. The algorithm
does not see Z. For a known partition and uniform stream orders use
aᵢ = 1/(4k) or aᵢ = 1/(4i(i+1)), rᵢ = 1. Fixed powers and constant
factors inside L cost only a constant factor outside. For example
if each marginal order has entropy deficit at most k nᵢ bits, the
first choice still gives O(n L(k)) irrespective of dependence.

**Application to a dependency graph.** Suppose each weight is
independent of the entire vector outside its closed neighbourhood.
Every independent set of the graph has mutually independent weights
by removing one vertex at a time. A proper k-colouring therefore
gives O(n L(k)). Greedy colouring in any order gives the stronger
O(Σₓ L(1 + deg(x))) by the second choice of aᵢ, as the colour of x
is at most 1 + deg(x). For example a complete bipartite dependence
graph permits arbitrary dependence between sides and costs linear
comparisons. The [earlier graph bound](GRAPH_ANCHORS.md) has a
constant depending on maximum degree.

## Run the same comparison algorithm

Use [group replay](GROUP_REPLAY.md) with its geometric tiers for
the public dₓ. Recall the facts needed here. At each visit on s
labels the posterior gap experiment issues a single report per
label against a growing sorted chain. The report uses at most m+5
bits, where m is a large absolute constant. Every report that does
not insert a pivot has conditional surprise at least m. The pivot
count is q. The local threshold d is the largest dₓ in the current
tier solve, including its carry. Every visited label has dₓ ≤ d.

For the proof only, take the true local optimum and the expiry
groups for the reported brackets. In every group of more than 16d
labels reserve the **last d** in the local order. The earlier
nonpivots in this group are eligible. If a sample hits the reserved
suffix, its latest group member supplies the correct gap report for
every eligible member. This includes the case where that proxy is a
pivot. Group membership can be decoded from the optimum and spanning
forest degrees before any reports are read.

Let V,F,Q count expected total visited volume, savings and pivots
in the capped traversal. With W = Σₓ L(dₓ), the bounds from group
replay are

    F = O(W),     Q ≤ F + V/8,
    expected eligible count ≥ 13V/16 − 5F.

Expected non-gap costs are O(V+W) with constant independent of m.
These include local solves on at most 16d labels each, performed
only when the saving pays for their size. All estimates sum over
the whole run. The posterior used by the algorithm is conditional
only on its actual public history.

## Choose a stream before taking samples

Condition on Z=z and the independent algorithm tape. For stream i
sample each of its labels independently with probability

    pᵢ = aᵢ/rᵢ.

Let Yᵢ be their identities and true induced order. Use these same
samples throughout the traversal. No part of the algorithm sees
them. For a large group let tᵢ count the stream's labels among
its d reserved witnesses. Some stream has tᵢ pᵢ ≥ 2. Indeed, for
each represented stream d aᵢ pᵢ ≥ 1. If all products were below
two then

    d = Σᵢ tᵢ ≤ 2d Σᵢ aᵢ ≤ d/2.

Assign the group to the first qualifying stream. Its sample hits
the suffix with probability at least 1−exp(−2) > 3/4, conditional
on the full input, z and tape. This is why assignment must precede
sampling. The stream name is inexpensive. Since aᵢ ≥ 1/√d for
every represented stream, a prefix code with lengths ceil(log₂(1/aᵢ))
costs O(d) per large group. One could also name a member of the
group by its local ID index given z.

## Share the header and keep the merges separate

Augment the pre-fallback transcript to a variable X. Just before
each visit's gap reports insert a header containing the local
optimum, forest degrees, insertion tree shape, eligibility mask
and assigned stream per large group. This costs O(s) bits.
The header can depend on future outcomes and z but never on the
sampling coins. It is used only in the proof. All ordinary replies
also occur in X. Given the tape the public transcript is recovered
by ignoring the headers. Writing H = H(X | Z,tape) with conditional
entropies averaged as usual,

    m(V−Q) ≤ H + I(Π ; Z).                                     (2)

Indeed the original transcript is a function of Π and the independent
tape, and its entropy before conditioning on Z includes the surprise
of every nonpivot. We do not apply that surprise bound conditional
on a header.

For each i separately the [source projection argument](THIN_VIEW.md)
applied to X at fixed z and tape gives

    I(X ; Yᵢ | z,tape) ≤ aᵢ (H(X | z,tape) + Dᵢ(z)).

To see this, lift the stream order to the reference source vector
conditional on that order, retaining divergence Dᵢ. The sampled
coordinates use each source with probability at most rᵢpᵢ. Given X,
projecting the source law onto exposed coordinates costs at most
the sum of the corresponding chain-rule terms of divergence from
the reference product. Exposure is independent of the lift and X.
Averaging gives the inequality, since information between X and
the lift is at most the entropy of X. Thus

    Σᵢ I(X ; Yᵢ | Z,tape) ≤ H/4 + E_z Σᵢ aᵢ Dᵢ(z).            (3)

For each report position, the preceding augmented history identifies
whether it is eligible and its assigned stream i. In the entropy
chain rule at that history write the report entropy as the reduction
from conditioning on Yᵢ plus the entropy remaining given Yᵢ.
The reductions sum to at most the left side of (3). For each i
they are a subset of the nonnegative conditional information terms
in the chain rule for that one view. This remains true with varying
lengths by padding terminated transcripts. The headers and ordinary
answers are charged just once, without any conditioning on views.

To bound the remaining entropies at one visit, fix i. In addition
to Yᵢ and the history through the header, give a private message:

* one hit flag per large group assigned to i,
* the merge of the local sampled suborder of i with the final pivot
  chain, putting a sampled copy first on equality.

Adding this side message to the conditioning decreases the sum over
assigned positions by at most its conditional entropy. Indeed their
information reductions are again a subset of a full chain rule,
this time for the gap reports at this visit given Yᵢ and the entry
history through the header. With the message every assigned hit is
determined at its turn by the proxy and the shape, exactly as in
[group replay](GROUP_REPLAY.md)
(the decoder already has the preceding reports). A miss costs at
most m+5 bits.

The **sum** of the private message entropies is O(s) in expectation
at this visit. There are at most s flags in all. The merge length
is known given the header, local labels and Yᵢ. Bound its entropy
by the cross entropy of a binary word model with sample probability
aᵢ. Let sᵢ be the stream size inside this visit. Averaged over
sampling the charge is at most

    q log₂(1/(1−aᵢ)) + pᵢ sᵢ log₂(1/aᵢ)
        ≤ 2q aᵢ + sᵢ.

The word model need not respect the counts. For each known length
it gives a probability distribution on all binary words. Expected
counts are legitimate because the entire visit, labels and header
are fixed before sampling. Sum using Σ aᵢ ≤ 1/4 and Σ sᵢ = s.
Sending a separately rounded integer bit length for every stream
at every visit could lose this bound.

## Finish the charge

Let Zhit be the expected number of eligible reports whose assigned
view hits. Then Zhit ≥ (3/4)(13V/16 − 5F). The entropy calculation
above gives, for an absolute C,

    H ≤ m(V−Zhit) + C(V+W) + H/4 + E_z Σᵢ aᵢ Dᵢ(z).

Combine with (2) and the pivot bound to get

    17mV ≤ 64 C(V+W) + 64 E_z Σᵢ aᵢ Dᵢ(z)
           + 48 I(Π ; Z) + 288mF.

Take m large enough to absorb the term in V on the right. The
original fallback and tape-fixing argument proves (1).

No joint contraction property for the views is used. For instance,
two independent fair bits each reveal zero information about their
parity while the pair reveals a whole bit. Choosing a stream *after*
seeing its sample would also invalidate the chain-rule charge.

[Lean](../../LinearMatroid/StreamReplay.lean) checks the existence
of a stream from the rate inequalities, the routing sum for
nonnegative information reductions and the final scalar estimate
over rationals. The entropy and source arguments and the recursive
composition are written proofs. The arbitrary-order linear bound
remains open. Singleton streams always qualify, but their list
indices can still cost the full general rate.

## A sparse projection chosen after seeing the order

Here is another consequence with **no supplied partition**. Let Z
give a subset S, possibly selected using Π. Assume that on every
supported order each label is selected with probability ≥ 1/h,
for an integer h ≥ 1. Conditional on Z=z compare the induced order
on S to a reference with source reuse ≤ r as above. Put D equal
to the mean conditional divergence. For any integer b ≥ 1 the cost is

    O(n L(hrb) + h I(Π ; Z) + D/(hb)).                               (4)

When a uniform random t-subset is independent of Π and the reference
is uniform, take b = 1 to obtain

    O(n L(ceil(n/t)) + (t/n) · (log₂(t!) − H(Π restricted to S | S))).

For example t need only be a vanishing fraction of n. When the
deficit is O(n²/t) and n/t is a tower of height j, this gives rate
O((1+j) log₂²(2+j)). The bound permits masks that never see both
ends of certain pairs.

**Proof.** Draw k = 16h copies Z₁,…,Zₖ independently conditional
on Π, and condition the analysis on their tuple U. Its information
cost is at most k I(Π ; Z) by conditional independence. Stream i
now consists of Sᵢ, allowing overlaps. Its average divergence after
conditioning on U is at most

    D + I(Π ; U).

Indeed the increase is the mutual information of that suborder
with the other copies given Zᵢ, bounded by I(Π ; U | Zᵢ) since the
suborder is a function of Π and Zᵢ.

Use aᵢ = 1/(4bk²), sample rate p = 1/(4brk²) within each stream and
threshold d = 64hbrk² in the comparison algorithm. The exposure
bound still holds. The weighted divergence in (3) costs at most
(D + k I(Π ; Z))/(4bk). Even if all streams contain all labels, the
sum of merge charges is at most

    2q Σᵢ aᵢ + k p s log₂(4bk²) = O(s).

On each fixed input and tape the visit and its d witnesses per
large group are independent of the copies. For one copy the
expected number of witnesses present is at least d/h. Since the
count is at most d, it reaches d/(2h) with probability at least
1/(2h). With probability ≥ 8/9 some copy reaches this
threshold. Assign to the first such stream, or to stream 1 if none
does. Given success the expected number of sampled witnesses from
that stream is at least p d/(2h) = 8, so the thinning hits with
probability ≥ 8/9. Both miss estimates use (1−a)^j ≤ 1/(1+ja),
checked along with the mean-to-probability step in
[Lean](../../LinearMatroid/StreamReplay.lean). The product exceeds
3/4. Stream names fit
in O(s) header bits. The hit bound is averaged over U and sampling,
exactly as needed in the last inequality. All other steps are
unchanged. This proves (4) since d is polynomial in hrb. The assignment uses the
random copies directly, so the earlier sufficient condition
d ≥ rᵢ/aᵢ² for a partition is unnecessary here.

For a known dependency graph another application is a distribution
on independent sets with vertex coverage ≥ 1/h. Independence of the
mask from Π gives expected O(n L(h)) comparisons. This includes
fractional colourings of total weight at most h by sampling colour
classes proportionally to their weights.

**Hard-prior consequence.** Suppose the record rate R diverges.
After any preparation costing o(nR) expected comparisons, choose
h,r,b with L(hrb) = o(R). Even allowing the projection channel and
its reference models to depend on that preparation, the average

    h I(Π ; Z | preparation) + D/(hb)

must be Ω(nR), where D also conditions on the preparation.
Apply (4) on each posterior and append the resulting trees to
the preparation. The record lower bound is nR. In particular the
sparse suborders in the uniform sample example must themselves
be far from any product reference. This last application concerns
arbitrary models and masks, beyond testing two disjoint samples.
