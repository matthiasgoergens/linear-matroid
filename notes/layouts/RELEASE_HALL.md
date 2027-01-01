# Matching the changes in a release

The factor-four estimate (2) already appears in [release context](../cuts/RELEASE_CONTEXT.md). The Hall identity generalises the matching interpretation to arbitrary allowed pairs. [Cut envelopes](../cuts/CUT_ENVELOPE.md) use one synthetic order for many real orders.

Fix a matroid, a reference basis B and the actual cheap-first order
(with public tie breaks). Write X = E ∖ B. A release frees rows R ⊆ B
and offers outsiders Y ⊆ X. Contract B ∖ R, delete X ∖ Y, solve and
restore the contracted rows. Write Q(R,Y) for this lifted answer and

    k(R,Y) = |Q(R,Y) ∖ B| = |B ∖ Q(R,Y)|.

Think of matching each displaced row to an incoming winner. The
matching may depend on the entire release. It need not be a sequence
of legal exchanges. **The algorithm never computes these matchings.**

## An exact obstruction

Draw any bipartite graph H of desirable pairs between B and X.
Let δ(Q) be the smallest number of undesirable pairs in a bijection
from B ∖ Q onto Q ∖ B. Then

    max over releases Q of δ(Q)
      = max k(R,Y) over rectangles R × Y containing no edge of H.   (1)

For the easy direction release just that rectangle. For the converse,
by Hall's theorem δ(Q) is the maximum of

    |S| − |N(S) ∩ (Q ∖ B)|

over S ⊆ B ∖ Q (add dummy neighbours to cover the deficiency, then
complete the matching arbitrarily). For U = S ∪ N(S) this is precisely
|B ∩ U| − |Q ∩ U|. By the [extremal release identity](RELEASE_RANGE.md)
the largest such loss on any fixed U is

    c(U) = k(B ∩ U, X ∖ U).

Indeed only rows inside and outsiders outside need be free. Here that
rectangle contains no edge. This proves (1). Equivalently start Hall
on the outsider side and use the largest gain on a cut.

## A fair colouring tests an entire partition

Allow precisely the pairs in the same block of a partition. Every
empty rectangle can be separated by a union of blocks, taking all
blocks meeting its row side. Enlarging either side never decreases k.
To see this, adding outsiders preserves previously displaced rows by
greedy closure, and freeing rows preserves winning outsiders by the
same argument in the reversed dual. Also k is separately subadditive
under splitting either side. On splitting the outsiders, each winning
outsider still wins in its own part because it has fewer predecessors.
Apply duality for the rows.

Colour each block independently with a fair coin and let T be the
union of heads. For unions U of blocks we get

    max_Q δ(Q) = max_U c(U) ≤ 4 E c(T).                           (2)

Split both sides of the rectangle for U according to T. Separate
subadditivity bounds its value by the sum of the four pieces. Each
piece fits inside the directed cut of one of

    T,  E ∖ T,  {x : U(x) = T(x)},  {x : U(x) ≠ T(x)}.

These four cuts have identical marginal laws for fixed U. Take
expectations **before** maximising U. One parallel pair in separate
blocks with the outsider cheaper attains four. The range w(U) of
winner counts over all releases equals c(U) + c(E ∖ U), hence

    max_U w(U) ≤ 8 E c(T).                                        (3)

## Sufficient for expected linear comparisons

Supply B and partitions at scales i ≥ 0 of maximum block size
bᵢ = 2^(2^(2^i)), using one block once bᵢ ≥ n. It suffices that

    E c(Tᵢ) ≤ C n 2^(−αi)   for any fixed α > 2.                  (4)

This is immediate from (3) and [fresh training](FRESH_BLOCKS.md).
The test is a hypothesis on the order. Nobody needs an oracle to
evaluate it. Preparing B and the partitions is extra.

Even random partitions drawn once in advance work if (4) holds in
joint expectation over the partitions and the colouring. Fix
2 < β < α and put D = Σᵢ 2^(βi) max_U wᵢ(U)/n for n positive,
where the maximum uses partition i. Then E D = O(1). Conditional on
the partitions use the fresh training proof with exponent β and
constant D. Its cost is O((1+D)n) since the range enters the local
bills linearly and the child potential multiplier is independent of
D. Neither the starting index nor the sampling rates use D. Use
independent coins for the solver.

## A tree consequence for a single order

Put the labels on distinct vertices of a supplied tree of bounded
degree Δ (take Δ at least two), with empty vertices allowed.
For **any fixed a > 2**, expected linear comparisons suffice if

    k(R,Y) ≤ C n / log₂(2+s)^a                                    (5)

whenever all distances from R to Y exceed s, for every integer s ≥ 0.
By (1) this means every release has a pairing with at most that many
pairs longer than s. Different thresholds can use different pairings.

Root the tree. Put t = floor(log_Δ bᵢ), s = floor(√t). Ignore finitely
many small scales using singleton blocks and the trivial n bound.
Cut edges whose deeper endpoint has a chosen depth residue modulo t.
Each component has at most t vertex levels, hence at most Δ^t vertices.
Mark labels within cyclic depth distance s of the residue. Choose a
residue marking at most n(2s+1)/t labels, possible by averaging.
Every path of length at most s crossing a cut has a marked endpoint.

In any pairing witnessing (5), at most the marked count plus the
long-pair allowance can cross components. Thus (2)'s equality bounds
max c(U) by their sum. The marked fraction is O(2^(−2^i/2)) and
log₂(2+s) grows as Θ(2^i), proving (4) with α = a.

**A single random experiment also suffices.** Charge each pair at
distance d the cost (log₂(2+d))^a. Choose scale i with probability
(1−2^(−γ)) 2^(−γi), where 0 < γ < a−2. With the preceding partitions
draw Tᵢ and release just B ∩ Tᵢ and X ∖ Tᵢ. If the expected minimum
total pairing cost in this experiment is O(n), then at scale i its
conditional mean is O(n 2^(γi)). Every pair crosses components, so
apart from the marked allowance each costs Ω(2^(ai)). This proves
(4) with α = a−γ. This argument needs no simultaneous guarantee on
all releases.

In particular linear total tree distance for every lifted answer
suffices, since this dominates the logarithmic cost up to a constant
on positive integer distances. The minimum total distance is exactly

    Σ_e | |B ∩ A_e| − |Q ∩ A_e| |,

where A_e is either side of edge e. Each edge must carry its net
imbalance, and matching opposite surpluses bottom up achieves equality.
This is at most F(B)+F(Q) for the [oriented area](MASK_SCALE_TRANSFER.md)
F(P) = Σ_e (r(A_e) − |P ∩ A_e|). Thus the earlier uniform area
hypothesis need only hold for lifted answers on this order, including
B itself.

For example take disjoint parallel triples on the line in order
b₁,a₁,…,b_q,a_q,y₁,…,y_q, with B the b's and each a cheaper than
its b, which is cheaper than its y. With prefix sides every release
has area at most q, whereas the basis of all y's has quadratic area.
Swapping the prices of b and y within each triple preserves the full
optimum but allows that distant basis as a release. A bound on just
the final answer therefore does not imply this criterion.

## Scope and checks

We still need a way to find useful partitions or otherwise handle
orders with large losses. For example in a uniform matroid of rank
n/2 with all outsiders cheaper, c(T) = min(|B ∩ T|, |X ∖ T|).
At scales with bᵢ = o(n) this has expectation Θ(n) by concentration
(each count has variance at most nbᵢ/4), even though selection is easy.

[Lean](../../LinearMatroid/ReleaseHall.lean) checks the cut excess
bound and the four-cut inequality given monotonicity and splitting.
Hall's theorem application, the probabilistic and tree arguments and
the algorithmic consequence are written proofs. The
[enumeration](../../scripts/check_release_hall.py) checks (1) and
(2) against all releases and bijections for sampled graphs, orders,
bases and partitions on binary matroids and Vámos.
