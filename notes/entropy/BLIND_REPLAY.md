# Replaying adaptive probes without knowing the answer

The [sparse sampling extension](TOWER_REPLAY.md) allows adversarial erasures even when the sampling rate tends to zero.

[Coarse replay](COARSE_REPLAY.md) also removes the need to see the full
sample order. Unordered batches with moving errors suffice.

[Probe replay](PROBE_REPLAY.md) needed the optimum G to translate
each target into a proxy in a random sample. On a slightly different
hard sequence we can **remove G from the decoder**. There is also
a quantitative version with a vanishing sample fraction and a growing
per-target budget.

Assume that expected linear comparisons fail for arbitrary matroids.
Use the size ceilings and diverging comparison rates R of
[hard splits](../rivals/HARD_SPLITS.md). We can choose near-record priors with
the same asymptotic hard-split properties. Put

    a = √ln R,     p = 1/a,     b = floor(exp(a/200)).

All statements are for sufficiently large R. Take a uniform sample S
of ceil(pn) labels independently of the input. Write Y for its label
set and induced order. Let P be any preliminary experiment costing
o(n√R) expected comparisons. Include independent random tapes in P.
The experiments do **not** see S. Then

1. Every comparison transcript U of expected cost C, including any
   preliminary stage, satisfies I(G ; U | Y) ≤ C/√R bits. In particular
   even **after giving the decoder Y**, a cheap experiment adds o(n)
   bits about G.
2. After P, run any deterministic adaptive chain experiment T as in
   [probe replay](PROBE_REPLAY.md), at most b queries per target.
   Then H(T | P,Y) = o(n). The bound is on **total** missing bits.
   It does not assert high probability of exact reconstruction.
3. There is such a T with H(T | P) ≥ (1−o(1))bn. Hence two disjoint
   uniform samples of the indicated size have conditional mutual
   information at least (1−o(1))bn between their induced orders given
   P and their identities. Both samples predict the same cheap
   experiment to sublinear conditional entropy without the basis.

The second claim also holds for larger independent uniform samples,
by thinning. This is a necessary condition for a superlinear lower
bound. Reading a sample's entire order can be expensive.

## Tilt the prior on the very same matroid

Take a maximiser of D/W at the ceiling as in HARD_SPLITS. Keep its
matroid and size n. Here D is optimal distributional comparison cost
among everywhere correct trees and W is the concave potential there,
between n and 9n. For any prior μ on this matroid set

    gap(μ) = R W(μ) − D(μ),     h(μ) = H_μ(G | Y).

Minimise gap + √R h over all such priors. This is continuous on a
finite simplex. Comparing to the original record gives gap ≤ n√R,
since gaps are nonnegative and h lies in [0,n]. Thus the deficit
divided by R is o(n). In every asymptotic hard-split calculation
the sole change is that composing the experiment and its children
has cost at least RW − n√R. The ceiling bound for children still
uses the original R and W.

Now append optimal trees at every history of U. The average posterior
D is at least D−C. Average W is at most W by concavity. The average
posterior gap therefore increases by at most C. Since the objective
was minimal, this pays for the entire decrease of √R h. The sample
kernel is unchanged given each history and input, so the decrease
is exactly √R I(G ; U | Y). This proves 1. The argument works for
any fixed observation channel from the input, chosen before tilting.
It gives a separate prior for each choice of channel.

In particular the chain rule gives

    H(T | P,Y) − H(T | P,Y,G)
      = I(G ; T | P,Y) ≤ I(G ; P,T | Y) ≤ (cost(P)+bn)/√R.

The right side is o(n). Simply using H(G) ≤ n on the original
record would lose a full linear term.

## Check the growing parameters

Let d=floor(ln R/(16 ln 36)), η=R^(−1/8). Use the final brackets
of T. The decision price for f certified labels now reads

    R E f ≤ C + n√R.

Consequently in [decision pricing, (3)](DECISION_PRICE.md#uniformly-over-all-candidate-bases)
add n√R to the comparison bill once, before multiplying by 36^d.
The proof still uses the original 9R ceiling solver. For clarity,
the hypothetical row probes of the
[bracket lemma](PROBE_REPLAY.md#1-count-neighbours-inside-a-private-bracket)
cost O((d+1)n/η) comparisons. They delete at most floor(ηn) failed
rows per polarity. In either polarity the expected number of off-chain
labels having at most d exchange neighbours strictly inside their
bracket is thus at most

    ηn + O(36^d (ηn + (cost(P)+bn+O((d+1)n/η)+n√R)/R))
        = O(n R^(−1/16)).

These probes are only for the bound. They need not be used by the
decoder. Likewise take parameter ceil(R^(1/4)) in
[chain sandwich](CHAIN_SANDWICH.md). At cost O(n R^(1/4)) it
certifies all but O(n R^(−1/4)) chain members. Thus the original
final chain has expected size O(n R^(−1/4)).

For each remaining target with more than d neighbours in its bracket,
the independent sample misses them with probability at most

    exp(−p d) ≤ exp(−a/100)

for sufficiently large R, since 16 ln 36 < 100. Together the expected
number of exceptions times b is o(n). Send their mask by subset coding
and their actual answers, costing o(n) expected bits. Use the
[proxy and insertion code](PROBE_REPLAY.md#2-replay-from-a-sample)
unchanged. Given G and Y the nearest sampled exchange neighbour on
the required side gives every nonexceptional answer. Inserting the
q chain members into the sample ordering costs
O(q+(q+1) log₂(1+n/(q+1))) bits, o(n) in expectation by concavity.
This proves the aided bound, and hence claim 2.

For 3 use the [posterior gap experiment](PROBE_REPLAY.md#4-generating-fresh-answers)
with m=b−5. Its at most 4·2^m+1 reports fit in b binary comparisons.
Every heavy hit gets inserted, so the expected number of heavy hits
is o(n) by the same chain bound. Every other report contributes at
least m bits of surprise. Finally apply the common-transcript
information inequality from probe replay. No independence between
the two induced orders is assumed.

[Lean](../../LinearMatroid/BlindReplay.lean) checks the defect, posterior
price, entropy subtraction and low-degree arithmetic over rational
scalars. The information identities, choice of prior and limiting
arguments are written proofs.
