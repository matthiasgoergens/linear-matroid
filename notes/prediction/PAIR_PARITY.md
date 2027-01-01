# One bit suffices — are there oddly many winning pairs?

[Ordinary parity](CUT_PARITY.md) on a random half has a sharp threshold on copies and yields exact separation along any chosen cut.

On an even number N of labels, draw a uniform perfect matching P.
Show it to the algorithm before it makes comparisons. Let G be the
minimum basis with public tie breaks. Ask for **one bit**

    Y = Σ_{xy in P} 1[x in G] 1[y in G]    (mod 2).

In words, are there an odd number of pairs with both endpoints in
the optimum? We do not ask which pairs, how many, or any individual
membership bits.

**Theorem.** The following are equivalent, for arbitrary matroids or
within any minor-closed class closed under direct sums.

1. Exact Las Vegas optimisation costs expected O(N) comparisons on
   every weight order.
2. In expected O(N) comparisons we can guess Y with probability at
   least 1/2 + ε for some absolute ε > 0.
3. At depth at most CN we can guess Y with probability at least
   1/2 + exp(−o(N)) for some fixed C and all sufficiently large N.

Success and cost in 2 and 3 average over the matching and private
coins, separately on every fixed order. The little-oh is uniform.
All structural work is free. In 3 depth matters, since rarely
running an expensive solver can give tiny advantage in expectation.

This is a quadratic function of the answer bits. The earlier
[group test](PARITY_GROUPS.md) asked for a slowly growing number
of linear parities. The question about a **single linear parity**
on a random half is still open. The interaction within a pair is
exactly what the proof below uses.

### An equivalent two-input version

Take two instances in the class with the same number of labels,
with unrelated orders. Randomly biject the labels of one to the
other. Ask for the parity of the intersection size of the two
optimal bases under this bijection. Comparisons need only be made
within instances. Both prediction criteria still suffice even if
required only when the two unweighted matroids are identical and
given as direct sums of copies of a common block, with known
successive price ranges. See the end of the proof.

## 1. A hard block for certifying any large set of bits

Solving exactly gives both prediction guarantees by truncation.
Conversely suppose that the exact worst-order expected rate per
label is unbounded. Fix C. The proof gives a distribution on
arbitrarily large inputs under which **every depth-CN tree**
has advantage at most exp(−Ω(N)). This also rules out 2 by stopping
a predictor of mean cost KN after 2KN/ε comparisons, losing at most
ε/2 in success. In fact the proof at C needs only a finite-size
record rate R > 16C.

Choose a size ceiling where the worst optimal expected rate R
through that size exceeds 16C. Fix a matroid M attaining the record,
of size b. By finite minimax there is an order prior under which
every exact deterministic tree costs at least Rb in expectation.
We can prune repeated questions and work with finitely many exact
trees. Mix in 1/32 of the uniform law to get a full-support prior π
with expected exact cost at least 31Rb/32. Let u > 0 be the smallest
atom of π. Both b and u are fixed for the rest of the argument.

On one copy run any partial experiment. At its leaf let F count
labels whose membership is constant over all compatible orders.
This is computable from the path alone. If Q is the comparison count,

    E[F − Q/R] ≤ b/32.                                         (1)

Indeed fix those decisions by contracting the certified winners and
deleting the certified losers. Greedy on the residual minor gives
precisely the remaining answer, at expected cost at most R(b−F).
This is the only use of minor closure. The combined algorithm is
exact, so the prior lower bound applies. No prediction repair
theorem is needed.

## 2. Exponentially few paths certify a quarter of all labels

Take m independent copies, N = mb even, in direct sum with public
successive price ranges. Condition on any matching and private
coins. At a fixed path the posterior is a product. Each comparison
restricts just one copy or has known outcome. Thus F adds across
copies, and any unresolved bit still takes each value with probability
at least u in its local posterior.

For clarity, let V(t) be the maximum expected exp(t(F−Q/R)) over
single-copy pruned trees. By (1) and finiteness,

    log V(t) ≤ tb/32 + O(t²)     as t decreases to zero.

The corresponding m-copy value is at most V(t)^m even with
adaptive interleaving. Use local conditional values at the current
cells. Stopping rewards multiply, and asking a question changes
one factor, discounting it by exp(−t/R). Induct from the leaves,
as in the [product argument](SHUFFLED_LIST.md#knowing-the-counts-cannot-lower-the-asymptotic-price).
Pruning predetermined questions only helps. Choosing a small fixed
positive t makes the log bound at most tb/16. At depth CN, F ≥ N/4
would give F−Q/R ≥ 3N/16. Markov therefore bounds this event by
exp(−tN/8). This estimate is uniform over the initial matching.

## 3. Extract independent interacting pairs

View each matched pair as an edge on the m copies, allowing loops
and multiplicities. Call an edge spoiled if it is a loop or has
another edge with the same unordered ends. Except with probability
exp(−Ω(N)), fewer than N/8 edges are spoiled.

Here is a proof. For a specified label its partner lies in its copy
with probability (b−1)/(N−1). Given an external partner, another
edge between those two copies has probability at most
(b−1)²/(N−3) by a union bound for N > 3. The expected spoiled count
is O(b²). Generate the matching by pairing consecutive positions of
a uniform permutation. A transposition replaces at most two edges.
Deleting or inserting one edge changes the spoiled count by at most
two, including the transition between multiplicities one and two.
Thus the exposure martingale has differences bounded by eight,
by coupling two possible next entries with a transposition on the
remaining positions including the current one. Azuma's inequality
gives the claim since b is fixed.

At a leaf outside both exceptional events, discard spoiled edges
and edges with even one certified endpoint. At least N/8 edges
remain. Take an induced matching of these in the **full** copy graph.
Each selection removes candidates incident with either selected
copy or any of their neighbours, at most 2(b+1)b candidates. Thus
at least N/(16(b+1)b) edges can be chosen. This choice may use the
whole transcript. Conditioning on the transcript already fixes it.

## 4. One edge cannot be cancelled

Condition further on the exact orders of all copies outside the
selected endpoints. The remaining copies retain their independent
local posterior laws. The bit Y is a constant plus, for each selected
edge, one term of the form

    x y  XOR  f(left order)  XOR  h(right order).

Here x and y are the two unresolved membership bits. There are no
edges between different selected pairs, and no second edge between
the two copies of one pair. All other contributions are thus local
functions, which can be arbitrary.

Choose one surviving order for each value of x and likewise for y.
Each of the four combinations has conditional probability at least
u². The XOR of the four displayed values is one. Both local functions
occur twice at each argument and cancel, while xy is one exactly
once. Hence neither answer can have probability greater than 1−u².

The terms on the selected edges are independent, so the absolute
bias of their XOR is at most

    (1−2u²)^(N/(16(b+1)b)).

Average back over the extra conditioning. Even the best predictor
at this transcript has advantage at most half this bound. Adding
the two exceptional probabilities proves the exponential claim.
The hard order is selected by averaging over the prior **after**
accounting for the random matching, so it need not depend on P.

For the two-input variant put half the copies on each side and use
a uniform random bijection between sides. Loops disappear. The
repetition probability per edge is at most (b−1)²/(N/2−1), and
the same permutation exposure argument applies. All other steps
are unchanged. In particular the hard distribution can draw the
two orders independently from the same law.

## What the reduction buys

The bit can equally use any fixed Boolean function of two inputs
whose four truth-table entries have odd parity. It differs from AND
by local terms and a constant. Even a different such function at
each pair works if specified independently of the hidden orders.
For XOR itself those four entries have even parity and the rectangle
argument fails.

The test leaves a concrete algorithmic problem. Can one predict
the parity of the intersection of two independently optimised bases
without recovering either? The proof gives a barrier if universal
linearity fails, not an algorithm meeting the test.

[Lean](../../LinearMatroid/PairParity.lean) checks the four-corner
identity, atom and bias bounds, joint XOR decay, record rearrangement
and induced matching arithmetic. The [tensor lemma](../../LinearMatroid/ShuffleGame.lean)
handles product induction with rational multiplicative weights.
The minimax, tail estimates, matching construction and full reduction
are written proofs.
