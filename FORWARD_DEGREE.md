# What remains after removing verified exchanges

Give a matroid any distribution on strict orders, with minimum
basis G. Let pᵢ = Pr[i ∈ G] and write wᵢ for the surprise in bits
of the realised membership, −log₂ pᵢ on a win, −log₂(1−pᵢ) on a
loss. Set Δ = Σ H₂(pᵢ) − H(G). Take any comparison transcript T,
including the coins. At the true basis draw the undirected graph
joining feasible exchange partners. Erase every edge whose weight
comparison is known from T, including by transitivity. One may
also restrict to an arbitrary set A chosen from T.

**Theorem.** If L is the set of vertices in A of remaining degree
at most d, then

    E Σ_{i∈L} wᵢ ≤ 8(d+1) [Δ + I(G ; T)].                    (1)

There is no conditioning on the identity of the low-degree labels,
no input size multiplier, and no restriction on original degrees.
In particular many vertices can have all their exchanges already
compared only if the transcript reveals information or the membership
bits already have substantial dependencies. The factor is linear in
d rather than the exponential dependence in the
[short circuit estimate](SHORT_WITNESS.md), which also handles
circuits unrelated to the actual basis.

On a [hard sequence](HARD_SPLITS.md) with Δ = o(n), any O(n)
comparison experiment still leaves almost every uncertain label
with a growing number of **uncompared actual exchange partners**.
Take A = {i : δ ≤ pᵢ ≤ 1−δ} for fixed δ > 0, so each such neighbour
is itself uncertain. Every term counted costs at least −log₂(1−δ).
This is a statement about the graph at G, even if the algorithm
cannot name G. Optimising over all feasible answers to collect a
union of possible exchanges can only increase degrees.

## A stronger reveal-order bound

After seeing T, imagine reading the true membership bits one at
a time for free. Pick each next label as a function of T, past
reads and independent coins. Let Dᵢ count the actual neighbours
of i read *after* i in this procedure. For every 0 < q ≤ 1,

    E Σᵢ wᵢ q (1−q)^Dᵢ ≤ Δ + I(G ; T),                        (2)

with 0⁰ = 1. In particular

    E Σ_{Dᵢ ≤ d} wᵢ ≤ 4(d+1) [Δ + I(G ; T)].                (3)

The bits are proof data. The comparison algorithm does not get
them. No further weight comparisons are allowed in choosing the
reveal order unless already included in T.

**Forced bits.** Once all actual neighbours of i have been read,
the bit of i is determined by the matroid and answers so far.
For i outside G, a different basis containing i must omit another
member of its fundamental circuit at G. Those members are exactly
its neighbours. For i in G use the dual. This works even when the
reader does not know that all the neighbours have been read.

**Budget.** For any such adaptive reveal order the expected sum of
the surprises of bits forced at their reveal is at most Δ + I(G ; T).
Indeed the divergence of the conditional answer law given T from
the original product averages to this quantity. Expand it by the
chain rule down the decision tree, conditioning on independent
coins. Each new label still has its original marginal under the
reference product. A forced branch contributes precisely wᵢ and
every other conditional divergence is nonnegative.

**Preliminary exposure.** Read an independent sample of labels
first, including each with probability 1−q. Simulate the original
reveal rule, feeding it the sampled bits only when it asks for
them. At an unsampled label read its bit and continue. The
simulated order is identical for every choice of the sample on
the same original input and rule coins. Conditional on that input
and those coins, i is unsampled with all Dᵢ later neighbours
sampled with probability q(1−q)^Dᵢ. It is then forced. Summing
these charges inside the budget proves (2). At q = 1/(2(d+1))
the conditional chance of missing at least one of at most d
neighbours is at most dq ≤ 1/2 by a union bound. This gives (3).

**Erasing known edges.** Read the complement of A first. Read A
in any cheap-to-dear linear extension of the comparison transcript.
Every compared neighbour of a loser lies earlier, so its forward
degree is at most its unerased degree. Reverse the extension for
winners. Apply (3) to the two separate orders and add, proving (1).
One may also do this in a projected problem after fixing the
exterior, with A selected using the answers of a preliminary
adaptive reveal phase, provided only previously unread labels
remain in A.

## A reciprocal bound and a limitation

Read the complement of A first, then A in uniform random order.
A vertex is last among itself and its neighbours within A with
probability 1/(1+deg_A(i)). Thus before erasing compared edges,

    E Σ_{i∈A} wᵢ / (1+deg_A(i)) ≤ Δ + I(G ; T).

The two extensions used in (1) need not have this last-place
probability on the residual graph. In particular one cannot
randomly reorder the remaining incomparable pairs independently
and assume the result respects transitivity.

For a uniform half-rank matroid and a uniform random order, the
entropy deficit is only logarithmic, but finding the middle cut
in linear comparisons reveals the full answer. Its information
term is linear. Thus (1) restricts the joint behaviour of hard
priors and experiments and supplies no standalone lower bound
against ordinary selection.

[ShortWitness.lean](LinearMatroid/ShortWitness.lean) checks
the forced-bit implication assuming the fundamental exchange
property and the thinning constant. The entropy chain rule,
simulation and two-order argument are written proofs.
