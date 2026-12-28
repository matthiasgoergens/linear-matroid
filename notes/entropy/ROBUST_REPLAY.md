# A hard matroid would force shared information after adversarial erasures

The [sparse sampling extension](TOWER_REPLAY.md) allows adversarial erasures even when the sampling rate tends to zero.

[Sparse views](VIEW_REPLAY.md) gives a direct expected O(n + J) solver
using the mutual information J between two small random suborders.

Assume expected linear comparisons fail. Take the **original**
[record priors](../rivals/HARD_SPLITS.md) with optimum G and diverging rate R.
Their optimal expected cost D is between nR and 9nR.

**Theorem.** Fix any sample density 0 < p ≤ 1/2. There are constants
δ,c > 0 depending only on p with the following property. After any
preparation P of expected cost o(nR), draw two uniform disjoint
samples A,B of size ceil(pn) (use floor at p=1/2) independently of
the input and preparation. On **each** side allow the following changes.

* Erase up to δn labels, in expectation.
* On what remains, give any proposed order missing at most 2^(cR)
  true members at each prefix length, as in [coarse replay](COARSE_REPLAY.md).

Let U,V be the resulting lists of label IDs. Even if both changes
are chosen jointly in hindsight knowing the order, coins, preparation
and both samples, for all sufficiently large records

    I(U ; V | P,A,B) ≥ c n R.

Thus a constant fraction of the whole comparison cost must survive
as shared information. This is stronger than a lower bound on the
information in complementary full suborders. Neither a small exceptional
set carrying the entire correlation nor a correlation confined to the
internal permutations of small adjacent buckets would suffice. The
algorithm witnessing this fact never sees either sample.

The claim is conditional on failure of linear comparisons. The constants
are small. We use a relative error budget on transcript entropy, unlike
the absolute o(n) budget of blind replay. In particular we can pay n
bits to send G and need no change of prior.

## Many available proxies without overusing any label

Use an integer d ≥ 2, a small parameter τ = 36^(−2d), load limit
k = ceil(d/τ), and m = floor(τR). First take d fixed and large
depending on p. Run the [posterior gap experiment](PROBE_REPLAY.md#4-generating-fresh-answers)
after P with parameter m. It uses at most m+5 comparisons per label.
Write T for the replies. Each label reports a heavy gap and joins
the growing chain or gives a light report of conditional probability
at most 2^(−m). Use only sufficiently large records that m ≥ 8.
With q final pivots, the chain rule gives

    H(T | P) ≥ m(n − E q).

The decision price and [chain sandwich](CHAIN_SANDWICH.md) at
parameter ceil(√R) give E q/n ≤ τ + o(1). The auxiliary comparisons
are for analysis only. They do not modify T.

For each nonpivot x, take the set of actual exchange neighbours at G
strictly inside x's final bracket. Construct lists greedily in any
order. Give x up to d distinct such neighbours that so far have load
below k, increasing their loads by one each. The saturated set Z at
the end has size ≤ dn/k ≤ τn. Each short list had fewer than d
eligible neighbours, so its target has fewer than d neighbours outside
Z inside the bracket. This construction uses the input but **precedes
sampling**. The lists need never be transmitted.

Here is the precise cost of short lists. In the
[bracket lemma](PROBE_REPLAY.md#1-count-neighbours-inside-a-private-bracket)
use the graph at G with the vertices of Z removed. For each polarity
take X to be the short-list targets outside Z on that side.
Add the mask Z to the forecast message. The sum of skipped entries
is still at most dn because only neighbours outside Z count.
Use O((d+1)n/τ) extra comparisons to leave at most τn failed rows.
Removing Z and those rows leaves every member of X of unverified
degree at most d. The [uniform bound (3)](DECISION_PRICE.md#uniformly-over-all-candidate-bases)
allows the deletion set to be chosen in hindsight. Per polarity it gives

    E|X|/n ≤ 2·36^d (70τ + 2τ + o(1)).

Here the original experiment costs at most (τR+5)n after P.
All auxiliary costs divided by nR tend to zero at fixed d. Thus the
fraction of short lists in expectation is at most
τ + 288·36^(−d) + o(1), counting Z just once.

On either sample a full list misses with probability ≤ exp(−pd/2)
for sufficiently large n by sampling without replacement. After this
draw **every** removed label can destroy at most k hits. With L the
number of exceptions including pivots, short lists and lost or absent
hits on this side, we have

    E L/n ≤ 2τ + 288·36^(−d) + exp(−pd/2) + kδ + o(1).

Take d so the first three terms sum to less than 1/100, then choose
δ = 1/(100k). In particular E L/n ≤ 1/32 eventually. Without the
load cap, deleting a single popular proxy could defeat many lists.

## Decoding and information

Take c = τ/1024. Condition on P,A,B and the proposed list on one
side. Send the exception mask, G and the two proxy histograms of
[coarse replay](COARSE_REPLAY.md) in O(n) bits. Use as proxy the
extremal exchange neighbour among **all surviving sample labels**,
ignoring the auxiliary lists. A surviving hit places this extremum
inside the bracket since all neighbours are on the same side of the
target. The histograms determine the proxy identities by uniqueness
of each row extremum.

The final chain shape, merge word and gap corrections in that note
cost O(n) + 2n log₂(1+2·2^(cR)) bits at most. Indeed q ≤ n and
s log₂(1+a/s) increases in s, where s is the surviving sample size.
For s=0 every target is exceptional. The decoder replays all
nonexceptional requests using the proxy gaps and reads up to m+5
actual bits at each exceptional label. Hence

    H(T | P,A,B,U) ≤ O(n) + 2cnR + (m+5)n/32,

and likewise for V. The samples were hidden from T, so
H(T | P,A,B) = H(T | P). Subtract both missing entropies from
this last quantity to obtain the theorem by the chain rule.
No conditional independence between the two lists is required.

## Where constant relative error would break the argument

With excess εs for fixed ε > 0, take true consecutive buckets of size
floor(εs)+1, outputting each bucket at its first extraction and then
empty batches for the remaining extractions in that bucket. This is a
legal first-report drain on the sample. With public flattening the
output given the sample IDs costs at most s log₂(1+1/ε) bits by
naming each label's bucket. For large R this cannot carry cnR bits,
even without erasures. This rules out extending the theorem to every
constant-error drain on a diverging record sequence. It does not
constrain an implementation allowed to use internal comparisons or
a sequence of adaptive drains.

[Lean](../../LinearMatroid/RobustReplay.lean) checks both incidence counts,
for saturation and for arbitrary erasures. The hard-prior reduction,
codes and entropy bounds are written proofs.
