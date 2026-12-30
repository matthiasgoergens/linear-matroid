# Can two more contractions knock out a sampled winner?

[A matching of intervening winners](NOMINEE_DRIFT.md) is forced when a batch produces few distinct nominees. Its expected shortfall costs at most two per group.

Here is a sufficient condition for exact optimisation in expected
linear comparisons on **all matroids**. It asks about a sample of
rank roughly one thousandth of the original. The constants are for
ease of checking.

Given two disjoint bases partitioning the ground set, choose a
reference basis B of rank q using expected O(q) comparisons. Minimise
in a strict order. Independently **release** each row of B with
probability p = 1/1024, contracting the rest. Keep all outsiders.
Write F for the free winners of this projection, so E|F| = pq.

For each label x imagine a separate observer who knows the entire
weight order. They may read any sample coins adaptively, then point
to at most two **unread** coins. Count a hit if x belongs to F and
forcing those coins to contract removes x from F. The choices for
different labels need not agree.

**Open target.** Can we choose B so the expected number of hits is
at least pq/10 on every order? The expectation includes preparation.
Only the choice of B needs an algorithm. Even the existence of the
observers can be proved in hindsight given B and the order, before
drawing the coins. They cannot start with a list of sampled winners.

The target is also necessary in a simple sense. Given a linear
solver, choose the optimum as B. Every released row wins and pointing
to its own coin always scores when it wins. The real question is how
to get a small fraction of this score without solving first.

This permits a different test for each winner depending on almost
the entire sample. A [fixed explanation](SHORT_RELEASE.md) is one
possibility. Below, even on a graph, the best fixed pair can lose
an arbitrarily large factor on an individual label.

## Why hits pay for the sample

Compute F once. For each contracted row release it alone and take
the union Z of all **new** winners. The [cocircuit batch](RELEASE_OVERLAP.md)
costs expected O(q) further comparisons. These are genuine global
winners by the greedy prefix test. No observer participates.

For any label, condition on the observer's transcript. The h ≤ 2
designated coins still have the product law. Fix all other coins.
If any hit is possible then the all-contracted corner loses and
some corner wins. On a path between them there is a losing corner
with a winning neighbour obtained by releasing one row. There x
belongs to Z. Each corner has probability at least p^h. The hit
probability is at most 1−p^h, which gives a poor ratio at small p.

**Use the bias in the other direction.** For h=1 the ratio of
hit to bonus is p/(1−p). For h=2, if both one-release corners
lose, the only possible hit needs both releases. A one-release
corner then pays for it at ratio p/(1−p). Otherwise the
all-contracted corner belongs to Z and pays for all hits at
ratio at most (1−p)⁻²−1. Thus

    E hits ≤ ((1024/1023)² − 1) E|Z|.

In fact this holds for every h with factor (1−p)⁻ʰ−1, even for
p > 1/2. Force the coins in sequence. The jth loss requires a
release at coin j and gives a bonus upon contracting it. The
previous j−1 coins have already been forced to contract, increasing
the probability of a bonus by at most (1−p)⁻⁽ʲ⁻¹⁾. Sum
p/(1−p)ʲ for j=1,...,h. The argument works on any event invariant
under changing the designated coins. Sum over disjoint such events.
One can even use overlapping events if at each bonus state for x
their total weight is at most one, counting hits with the same weights.

At the target we obtain E|Z| ≥ 44pq. The [nested half samples](RELEASE_OVERLAP.md#paying-for-the-exact-projection)
use expected O(q) filtering comparisons and at most 22pq expected
recursive ground size for F. Ten halvings of 2q give one bottom call of mean size 2pq.
Each of ten filtered calls has mean size at most 2pq. Thus decisions pay twice the recursive volume. Apply the
[two-base reduction](PARTIAL_STEP.md) at each step, with artificial
copies last so all winners are real. Current size is at most 4q.
Summing the conditional bounds until all decisions are made gives
expected O(n) local cost and at most n/2 expected child size.
Equivalently first generate the tree with exact mathematical answers.
Its expected total size is at most 2n, giving almost sure termination.

## Two checks on the quantifiers

**Adaptivity helps.** Make a path of m links. For each link add k−1
leaf edges from its left endpoint to fresh leaves. These edges and
the path form B. Give every leaf a cheap edge to the right endpoint
of its link. Next in price comes a shortcut x joining the path's
ends, then B. After the cheaper edges, each link has k parallel rows.
The shortcut wins exactly when some link has all k rows released.
If desired, extend the cheap edges and shortcut (a forest) to a
second disjoint basis with expensive parallel copies.

Fix p and take m = p^(1−k) for reciprocal integer p. Any fixed two
rows can kill x with probability at most 2p^k by a union bound.
Read the first k−1 coins of each link. If exactly one link has all
of them released, point to its last coin. This gives hit probability

    p (1−1/m)^(m−1) ≥ p/e.

This separates the tests per label. It gives no whole-instance gap.

**Reading the pointed coin breaks the bound.** In a uniform matroid
of rank q with cheapest outsider x, x wins iff any row is released.
Point to the sole released row whenever there is exactly one.
The hit probability is qp(1−p)^(q−1), whereas x is a bonus only
with no releases, of probability (1−p)^q. The ratio is q times
the allowed one-coin ratio. Also, putting a whole outsider basis
before B gives at most one distinct bonus in total on every draw.
A universal proof needs to use prices when choosing B or to allow
other productive steps, such as selection on this example.

## A second use for low rank

Use the [rank path recursion](RANK_PATH.md) on the quarter sample
A of rank s ≤ r. Now a coin contracts an entire packet of labels
in A, possibly overlapping other packets. Z still counts distinct
new winners and the two recursive ranks still sum to s−|Z|.
The proof for h coins is unchanged.

Suppose the sum of packet ranks is at most Dr and a fraction δ of
r winners of A can each be blocked by some h packets together with
their cheaper predecessors. Neither the winners nor their packets
are supplied. Contract packets independently at rate a with
aD ≤ δ/2, using any fixed positive a < 1. At most aDr winners
disappear in expectation by subadditivity of rank. Every remaining
target is a hit for its fixed choice of packets. Consequently

    E|Z| ≥ δr / (2(a⁻ʰ − 1)).

The same calculation holds in expectation over A and preparation.
For a way to count the targets, choose disjoint price windows,
each with its own union C of up to h packets. Between cheap prefixes
P and Q bracketing a window, count

    [rank(P ∪ C) − rank(P)] − [rank(Q ∪ C) − rank(Q)].

This is exactly the number of winners in the window lost by contracting
C, by subtracting greedy prefix counts. Windows, endpoints and
unions can all be hidden. Individual packets may have growing rank b
provided the [batch cost](../batches/BATCH_CORRECTION.md)
O(n log₂(2+br/n)) stays within the desired budget.

In particular on the hypothetical divergent [rank-sensitive records](../repair/RANK_LIST.md),
any affordable preparation of such packets has expected best total
window score o(r) for every fixed D,h. More generally even adaptive
unread probes must have o(r) expected hits at any fixed interior
bias, since E|Z| = o(r) there. This last obstruction concerns a
possible gap in the rank-sensitive bound alone.

## Proof scope

[PacketProbe.lean](../../LinearMatroid/PacketProbe.lean) proves the
guarded inequality for arbitrary h at contraction probability 1/(c+1),
its application to overlapping packet contractions, the rank identity
for a window and the numerical recursion budget. The general-bias
argument, aggregation over transcripts, examples and recursive
assembly above are written proofs. The main target remains open.
