# Choose the exchanges in advance

Fix a bipartite graph on n labels. A proposed exchange is active if
its key is cheaper than its row, breaking ties by label. Choose any
public order of the edges. Scan in this order, accepting an active
edge if neither endpoint has been used. We want the **list of accepted
edges**, without learning what blocked every rejected vertex.

Let k be the maximum size of an active matching and put
L(x) = 1 + log₂ log₂(2+x). For every fixed input the expected comparison
bounds are

* O(n + k log(2+k) L(k)) for the entire list, without knowing k,
* O(n + t log(2+t) L(t)²) for the first t accepts, or all if fewer.

We can always cap the cost at sorting by falling back after n log₂(2+n)
comparisons. Computation on public data is free. The order can depend
on previous observations if we use fresh coins for this call.

Why pay for an order? Give edges public nonnegative prices and take
the dearest first. Each prefix of the output earns at least **half
the best total price attainable with that many disjoint exchanges**.
To compare with any matching of at most t edges, remove its edges
touching the next greedy choice. There are at most two, each at most
as expensive as that choice since all remaining edges were available.
If none touch and the remaining matching would exceed the remaining
budget, remove one arbitrary edge instead. When greedy runs out no
remaining edge can be available. This charges all prices at most twice.
The entire scan also gives a factor-two cardinality estimate for every
public priority cutoff simultaneously, by maximality in each prefix.

For a reference matroid basis use its fundamental exchanges, possibly
restricted to those crossing a proposed partition. Each pair improves
the reference basis individually. Simultaneous exchange need not work.
For instance in a rank-two vector matroid two parallel copies of the
sum of the two basis vectors can each replace either basis element.

If all we want is a [cover](PIVOT_COVER.md), expected linear comparisons
suffice whatever k is. Even [priced witnesses](PRICED_WITNESS.md) need
no prescribed matching. For [any maximal matching](STABLE_MATCHING.md)
we have a better bound. The extra demand here has a genuine cost.

## A chain of changes with just one direction

Call one side applicants and the other slots. Add applicants while
keeping all slots. After **every** edge of the scan,

* every previously occupied slot is still occupied,
* every previously free applicant is still free.

Initially both hold. If the smaller scan takes an edge and the larger
doesn't, the applicant was free in both, so the slot was already taken
in the larger. If only the larger takes it, the slot was free in both,
so the applicant was absent or already taken in the smaller. This
proves both invariants even if many partners change. In particular the
number accepted cannot decrease when adding vertices on either side,
by applying the first invariant one side at a time.

Removing vertices that never matched preserves every decision on the
remaining vertices. Simply replay the scan. No accepted edge was removed.

## Many applicants, few slots

With m applicants and b slots, return immediately if b = 0. If m ≤ b,
sort all labels. Otherwise independently sample half the applicants
(fair coins), and recursively solve with the same slots. Record when
each slot was occupied, using infinity for an unused slot.

Keep all sampled winners. For each absent applicant x consider all its
potential edges **earlier than the recorded use of their respective
slots**. Keep x if any such edge is active. This is one minimum query
and one threshold test per absent row, reversing to maximum for absent
keys. Empty lists fail. The sets are known from the public order and
the pilot output, so [batched extrema](../../THEORY.md#verification-and-sampling)
cost O(m+b) expected comparisons in total.

The test is exact for inserting x alone. Until its first success the
scan agrees with the pilot on every other applicant. Thus for *every*
applicant x, sampled or absent, the keep bit says whether x wins in
the sample with x forced present. By the invariant all full winners
survive. Conditional on the other coins the keep bit is independent
of x's coin. Hence

    E[number kept] = 2 E[number of sampled winners] ≤ 2b.

Sort the slots and locate each survivor among them by binary search.
This reveals every needed cross comparison. Replay on survivors to
obtain the exact output. The expected local cost is O(m+b log(2+b)).

The expected total applicant count along the recursion is at most 2m.
The chance of needing another level after j thinnings is at most
min(1,m 2⁻ʲ/b), by imagining the thinning continues even after stopping.
Thus the cost including the base case is

    O(m + b log(2+b) (1 + log⁺(m/b)))
      = O(m + b log(2+b) L(b)).

Here log⁺ is the positive part, zero also at zero. Use
log⁺ x ≤ log₂ A + O(x/A) with A = log₂(2+b).

## Reducing both sides

Find a [random greedy cover](PIVOT_COVER.md) C in expected O(n)
comparisons. Its size s satisfies E s ≤ 2k. Run two separate pilots.

1. Outside rows apply for cover keys.
2. Outside keys apply for cover rows.

Every active edge touches C. Thus the first pilot is exactly what
happens if we remove the cover rows, since outside keys then do
nothing. Adding back cover rows can only cost outside rows matches.
The other pilot gives the symmetric guarantee. Keep C and the winning
applicants of both pilots. These at most 2s vertices contain every
full winner. Sort them and replay.

Conditionally on C the cost after finding it is O(n+s log(2+n) L(n)).
Taking expectations uses only the first moment of s. If k ≥ √n the
logs can be written in terms of k, and otherwise the extra term is O(n).

## Stop after t accepts

Take t ≥ 1. At size m ≤ t sort. Otherwise sample every vertex
independently with probability 1/2 and recursively find the first t
accepts in the induced graph. Cut the public list just after the
sample's t-th accepted edge, using the whole list if there were fewer.
The monotonicity of counts in every prefix makes this safe. Run the
full algorithm above on this prefix at the current level, and take
the first t outputs.

Why is the matching number K of this random prefix small? For each h
fix the **earliest** prefix with an active h-matching and fix one such
matching before sampling. If there is no such prefix the tail is zero.
If K ≥ h the sample's greedy matching on that fixed prefix has size
at most t. It is maximal there, so its endpoints hit every surviving
edge of the fixed matching. Disjointness gives independent survival.

    Pr[K ≥ h] ≤ Pr[Binomial(h,1/4) ≤ 2t].
    E K ≤ 4(2t+1).

For the sum of tails count trials until success number 2t+1 in a
sequence of independent trials of success probability 1/4. This
argument avoids conditioning the sample on its own cutoff.

Using fresh coins for the full solve, expected local cost is
O(m+t log(2+n) L(n)). Summing as before gives

    O(n + t log(2+n) L(n) (1 + log⁺(n/t))).

For t < √n the extra term is O(n). Otherwise replace n by t inside
the first two logarithmic factors and use the same log inequality
with A = log₂(2+t) L(t). This gives the stated prefix bound.

## An unavoidable sorting term

Take a complete k by k graph with known key order. Put one row in
each gap immediately above a key, including above the last, in a
hidden permutation. Scan keys from most expensive to cheapest with
any fixed row order within each key. Each key has exactly one active
unmatched row when its turn comes. The output identifies all k!
permutations, requiring Ω(k log k) comparisons even in worst-case
expectation by the uniform distribution on permutations. Isolated
vertices can pad the example. Already the first k/2 accepts have
k! / ⌈k/2⌉! possibilities for even k.

Thus prescribing the order can reintroduce sorting even though no
first blocking neighbour is requested. It remains open here whether
the extra L factors can be removed.

## Verification

[Lean](../../LinearMatroid/OrderedMatching.lean) proves dominance, the
connection between availability and the output, distinct endpoints,
monotonicity of length under adding rows, the absent-row test and
exact replay. The symmetry argument, sampling, cost, price guarantee
and lower bound above are written proofs. The
[exhaustive check](../../scripts/check_ordered_matching.py) exercises all 512 active
graphs on three rows and three keys in three orders, including all
covers and samples. At this size the numerical tail bound is vacuous.
