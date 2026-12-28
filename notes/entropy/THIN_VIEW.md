# One hidden sample suffices if it loses information

[Assigning reports to streams](STREAM_REPLAY.md) gives explicit bounds for growing numbers of streams and sparse hidden projections.

[Group replay](GROUP_REPLAY.md) allows nonuniform sampling and gives an explicit near-log-star dependence on source sharing.

[Sparse views](VIEW_REPLAY.md) uses two suborders with small mutual
information. A single sample gives a different sufficient condition.
It should often meet a set of possible exchange partners while
revealing a smaller fraction of the information in a transcript.

**Application.** Arbitrarily interleave a fixed number of streams.
Within each stream the order has a realisation by keys computed from
independent random inputs, each input feeding at most r keys, for
fixed r. The streams may be **arbitrarily dependent**. Choose the
interleaving even after seeing all the orders. On every matroid
exact optimisation takes O(n) expected comparisons under this law,
with a deterministic tree correct on all orders. No common model of
independent inputs across streams is needed.

More generally, the streams can be hidden, overlap and use different
models. We charge their marginal divergences. This combines the
single-label coverage of [contact forests](CONTACT_FOREST.md) with
the [bounded sharing](READ_LIMIT.md) model. The proof below for this
model has no need for the nonedge coverage of [adaptive sources](ADAPTIVE_SOURCES.md).
That result also works under a more general box inequality.

## A single-view criterion

Let Π be the strict order including public tie breaks. A hidden view Y
gives a subset and its induced order, possibly with extra data.
For constants d ≥ 1 and 0 ≤ b < a ≤ 1 assume

1. Given any supported Π, each d-set meets the subset with probability
   at least a.
2. For every deterministic finite transcript T computed from Π,

       I(T ; Y) ≤ b H(T) + B.

It suffices to check 2 for the comparison client below, separately for
each fixed independent random tape. The joint law of Y and Π stays
the same for all tapes.

**Theorem.** On every matroid the expected comparison bound is
O_{d,a−b}(n+B). The algorithm uses the prior on Π but never sees Y.
Unweighted computation is free.

Run [the sparse-view algorithm](VIEW_REPLAY.md#one-visit) unchanged,
with the parameters below. Reuse its capped traversal, notation and
one-view code. All entropies in this paragraph condition on the public
independent tape R. Write V for expected visited volume, Q for pivot
count and L for low-count nonpivots across visits, all in expectation.
At each rich label choose d exchange neighbours in its bracket before
exposing Y. Even though recursive calls overlap, the client never
consults Y. Therefore expected hits are at least a(V−Q−L).

For the whole transcript T before fallback, put H=H(T|R). Each light
report gives at least m bits of surprise. At a hit the sampled extremal
neighbour gives the reply using the local basis, chain shape and merge
word as in the sparse-view proof. These cost only linear bits per visit.
Hence for a constant K independent of m,

    m(V−Q) ≤ H,
    (1−b)H ≤ H(T|R,Y) + B ≤ m(V−a(V−Q−L)) + KV + B.

Subtract to get

    m(a−b)V ≤ m(2Q + aL) + KV + B.

Use the certified progress bound Q+L ≤ 5·4^d n + 7·4^d ηV.
Choose η=(a−b)/(56·4^d), then m ≥ max(8,4K/(a−b)). Absorbing
the two volume terms gives the claimed bound including fallback.
As before one can fix a tape of at most mean cost. Crucially, the
information inequality is applied **once**, without assuming it
still holds in any posterior or for a restricted matroid.

## A projection onto keys with bounded sharing

Let Z be finite hidden data specifying a set S. Conditional on every
supported Π each label belongs to S with probability at least γ > 0.
For each z let Q_z be a law on orders of S obtained by computing keys
from finitely many independent sources, each used by at most r labels.
The sources may have arbitrary alphabets and a label may use any number
of them. Write

    D = E_z KL(law(Π restricted to S | Z=z) || Q_z).

Then the cost is

    O_{r,γ}(n + I(Π ; Z) + D).

For the stream example choose the index of a uniformly random stream
independently, with its label set. With fixed streams γ is at least
the reciprocal of their number, I(Π ; Z)=0 and D is the average
of the marginal divergences. For a hidden ordered partition into k
streams the partition itself can be included in Z at cost ≤ n log₂ k.
In that case use the **conditional** stream laws for D.

**Thin the projection.** Give Y the variable Z and the induced order
of a fresh Bernoulli(p) subsample of S, with p=γ/(4r). Equivalently
toss coins on all labels first and intersect with S. In any d-set,
the first successful coin in ID order, if present, chooses a label
independently of S conditional on Π. Thus the hit probability is at
least γ(1−(1−p)^d). Choose d=ceil(1/p) so a=γ/2 works.

**Bound information.** Fix z and lift the target to a source vector X
by sampling from the reference conditional on the actual suborder.
This preserves its divergence D_z from the reference product law Q
on the sources. Assume finite divergence, since otherwise the bound
is vacuous. Include all thinning coins in the view for the upper
bound. Conditional on z the random set J of sources feeding at least
one sampled key is independent of X,T, and Pr[j ∈ J] ≤ rp for every
coordinate. The induced suborder is a function of the coins and X_J.

For each t, let P_t be the law of X conditional on z,T=t. By the
chain rule for divergence against the product, write KL(P_t || Q)
as a sum of nonnegative coordinate costs in a fixed order. For any
fixed J the marginal divergence on J is at most the sum of the costs
in J. Indeed a retained coordinate now conditions on fewer predecessors,
which decreases its mean divergence by convexity. Equivalently one
can use the marginal divergence increment identity, in which the
difference is a conditional mutual information. Averaging over J,t,

    I(T ; X_J | J,z)
        ≤ E_{J,t} KL((P_t)_J || Q_J)
        ≤ rp E_t KL(P_t || Q)
        = rp (D_z + I(T ; X | z)).

Conditioning on the coins instead of J gives the same information
because the coins are independent given z and the selected coordinates
depend on them only through J. Consequently

    I(T ; Y) ≤ I(Π ; Z) + rp D + rp H(T).

This gives b=γ/4 and concludes the proof. In fact it is enough that
the sampled **relative order** can be read from an independent
selection of source coordinates with those exposure probabilities.

## Why use information about the transcript?

Take two copies of the same uniform permutation of N names, one
stream after the other. For two disjoint uniform samples of any fixed
positive density p, the first sample's first stream and the second
sample's second stream share Θ(N) names in expectation. Conditional
on the masks they reveal exactly the same uniform relative order on
those common names. Thus the two-sample mutual information is
Ω_p(N log N) by Jensen on log-factorials. The one-view bound above
is linear. Other methods also solve this example, including grouping
copies before taking a cut. The distinction is between information
tests on the samples.

[Lean](../../LinearMatroid/ThinView.lean) verifies the two weighted exposure
bounds and the transcript inequality over rational scalars. The
divergence argument and composition with the sparse-view solver
remain written proofs.

[Substitute orders](PROXY_GAPS.md) need only respect disjoint gap
intervals. They handle lists where every sufficiently large true
suborder discloses the entire input.
