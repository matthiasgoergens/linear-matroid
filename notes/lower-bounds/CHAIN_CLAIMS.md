# Pooling short proofs along sorted chains

**Update.** [Restarting the search](CLAIM_BATCHES.md) removes the
additive error term for two-sided short proofs.

**Update.** [Sampling both ends of paths](REACH_CLAIMS.md) extends
the test construction to comparison graphs excluding a fixed clique
minor, including all planar comparison graphs.

**Theorem.** There are n labels in an unknown strict order and m
queries. For each query we have a target x, at most k known sorted
lists of other labels, and an arbitrary monotone Boolean function
of the lengths of their prefixes cheaper than x. For fixed k we can
answer **all** the queries in O(n+m) deterministic comparisons.

Lists may be arbitrarily long. They can overlap, differ between
queries, and occur in arbitrarily many queries. We need no cross-list
comparisons in advance. The algorithm is for the comparison model,
with potentially exponential uncharged work.

For example each query may give its own graph of acceptable pairs
between two sorted lists. Does the cheap prefix contain a pair?
The [two-chain obstruction](SHORT_COVER.md#one-bit-between-two-chains)
shows how one such bit can take logarithmically many adaptive extrema
queries. Here even a linear number of these bits together cost only
linear comparisons. This is also a special case of the
[hypergraph threshold problem](PAIR_CERT.md) with ordered side data.

## A more general search theorem

For a target x, a loss claim T is a list of at most d labels required
to be cheaper than x. A win claim U requires at most d labels to be
dearer. Use d ≥ 1. In a query each occurrence is tagged by one of
the known chains containing its label. Suppose

1. every opposite pair T,U has some y in T and z in U tagged by the
   same chain, with z no later than y in that chain,
2. on the actual input at least one claim per query is satisfied.

The families can be arbitrarily large. The second requirement is
a promise on this input alone. Under these hypotheses all m signs
can be determined in

    O(d² [m + d (m + n log₂(1+dm/n))])

deterministic comparisons for n ≥ 1. If each query has only k chains,
replace the outer d² by min(k,d²). Empty targets with a constant answer
can be handled directly.

For the monotone functions above let true mean loss. A sufficient
prefix vector gives a loss claim using its last included label on
each nonempty prefix. A false vector gives a win claim using the first
excluded label wherever there is one. The actual vector supplies a
true claim of one sign. Every sufficient vector exceeds every false
vector on some coordinate, giving the common chain and inequality.
Thus d = k works for k ≥ 1.

## How to count the possibilities

Enumerate all orders respecting the known comparisons and the promise.
For each, record its sign vector. At each target of loss sign choose
the cheapest loss claim in the following sense. Give label i of rank
r (starting at zero) price 2^r and minimise the sum of prices in the
claim. Use the reversed order for wins. Discard redundant tests of
the same label in a claim for pricing, and fix one tagging per equal
endpoint set **among the given claims**. Keep all its tags for testing.
Distinct endpoint sets have distinct prices. A satisfied claim beats
every unsatisfied one since even its largest label is cheaper than
any violating endpoint in the relevant order.

Keep just the distinct vectors of signs and chosen claims as records.
There are at most

    N = 2^m binom(n+dm,n)^2

records. For fixed signs, count how often each endpoint occurs in
the chosen loss claims, and separately for wins. Each histogram
has total at most dm. Two records with these same data must coincide.
Evaluate both loss assignments at prices realising the first. Any
difference would strictly increase their sum of prices, impossible
for identical histograms. Repeat for wins. This works because the
minimisation is over **all** claims of that sign, independently at
each target. We do not restrict the minimisation to satisfied claims.

## How to spend the information

Keep one copy of each remaining record. Process one target at a time.
Take its majority sign and call those records the pool. Describe a
loss majority. Reverse the order and signs for a win majority.

* Call z on a chain heavy if at least a 1/d fraction of the pool
  requires some y at or after z on that chain in this target's claim.
* Compare x to the last heavy label on each chain having one.
  Stop the trial on the first failure.
* If all are cheaper than x, report loss. Otherwise x is cheaper
  than the failed label. Delete the pool records requiring a label
  there or later on this chain. Retry this target.

There are at most d² chains to test. Each heavy chain has at least
a 1/d fraction of the pool and each record contributes to at most
d chains. A pass blocks **every** win claim U. Each pool record
conflicts with U through one of its at most d endpoints. Some endpoint
therefore is heavy and is known cheaper than x. The promise gives
the answer. A failure removes at least 1/(2d) of all records and
never removes the true record. In particular the bound charges actual
record deletions along a single run. It needs no independence between
targets or between failed tests. No conditioning on successful trials
is necessary.

There are m passes and at most 2d ln N failures. The stated estimate
uses binom(n+dm,n) ≤ [e(1+dm/n)]^n. On an input violating the promise,
stop if records run out. The next application avoids that possibility.

## Dropping the promise

A tempting shortcut is to apply [short-cover compression](SHORT_COVER.md)
to the chain IDs. This is unsafe. Even if T and U both use chain i,
the endpoint y of T might precede z of U, leaving both tests feasible
on i. Preserving intersections can destroy ordered conflicts.

Instead allow a third sign, blank, exactly when neither family has a
satisfied claim. Give it an empty record entry. Let h be the number
of actual blanks. Keep condition 1. For any fixed ε > 0 the following
deterministic O_{d,ε}(n+m) comparison algorithm makes at most

    h + ε(n+m)

mistakes against any ground truth respecting the satisfied claims.
We need no knowledge of h. This bound includes mistakes at targets
where a short proof exists.

Start with unit record weights and at most N' = 3^m binom(n+dm,n)^2
records. Choose an integer b ≥ 2 such that log₂ N' + m ≤ (b−1) ε(n+m).
For fixed d and ε a constant suffices. Write ρ = 2^(−b).

* If at most a ρ fraction of current weight is nonblank at the
  current target, skip it with an arbitrary bit. Multiply the
  blank records' weights by ρ and leave the others unchanged.
* Otherwise run one trial with the heavier nonblank sign, using
  weighted fractions. On a pass output that sign. On failure
  delete the conflicting records and retry as before.

A skip multiplies total weight by at most 2ρ. Each failed trial
removes at least ρ/(2d) of it. If s skips include t actual blanks,
the true record still weighs ρ^t. Thus with f failed trials,

    ρ^t ≤ N' (2ρ)^s (1−ρ/(2d))^f.

This bounds f by O_{d,ε}(n+m) since t ≤ m. Taking logs
gives (b−1)(s−t) ≤ log₂ N' + t. Hence at most ε(n+m) nonblanks
are skipped. Every pass on a nonblank is right. The remaining h
blanks can each cost one mistake, regardless of how they were processed.

## Application to arbitrary matroids after comparisons P

For each live x list every feasible loss and win star of size at most
a. [Redirection](REDIRECT.md) means that this covers outcomes having
any actual certificate of at most a comparisons. Remove forced tests.
For each opposite pair T,U there is some z in U and y in T with
z ≤_P y. Otherwise placing x immediately after the forced predecessors
and the downsets of T would satisfy both stars.

If P is a disjoint union of sorted chains, just tag the literals by
their chains. More generally one may expand the stars with entailed
tests. For example choose chains of separator labels. For a loss
endpoint y use the last separator ≤_P y on each assigned chain.
For a win endpoint z use the first separator ≥_P z on each assigned
chain. Omit nonexistent separators. Use labels other than x.
Require that for every opposite pair there be a common assigned
chain containing some separator between z and y inclusive. Then
condition 1 holds. At most k assigned chains per endpoint give d ≤ ak.
The tags and chains can depend on the target and even on the claim.
All these are unweighted choices. This allows arbitrarily long
chains even when covering their order relation by rectangles would
require growing incidence.

Consequently a sufficient preparation on each minor is as follows.

* Spend expected O(n) comparisons obtaining P and such a system of
  bounded length claims.
* On every input leave at most n/32 actual blanks in expectation.

Take m ≤ n and ε = 1/192. Predicted symmetric difference is at most
n/24 in expectation, so [shared-sample repair](../repair/SQUARE_REPAIR.md)
gives exact expected linear optimisation. This condition concerns
actual proofs. No short guarantee on other completions of P is
required. We do not know how to prepare every matroid this way.
Even a transcript with few edges before transitive closure need
not be a disjoint union of chains.

## Verification

[ChainClaims.lean](../../LinearMatroid/ChainClaims.lean) proves injectivity
given strict individual prices, the covering count, the heavy chain
budget, the successful test implication and the majority shrink
inequality. It also checks the rescaled weight change and skip
bound. Enumeration, price construction, tags, and the comparison
and repair bounds are mathematical arguments.

[The executable check](../../scripts/check_chain_claims.py) tries every interleaving
of three two-label chains on 60 generated systems. It checks histogram
uniqueness, every elimination, correctness on nonblank passes and the
joint weight bound. It uses b=2 to exercise skips even on tiny instances.
