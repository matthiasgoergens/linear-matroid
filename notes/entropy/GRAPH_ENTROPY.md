# Learning the directions of an arbitrary graph

**Update.** [Keeping failed searches](STAR_ENTROPY.md) removes the
log log factor throughout, including for adaptive requests.

We know a graph on n labels. A hidden strict order directs every edge
from cheaper to dearer. Comparisons between **any** labels are allowed.
We want the direction of every edge. In particular a correct answer
should be certified even on inputs of prior probability zero.

**Theorem.** For any known prior on orders let H be the joint entropy
in bits of the requested directions X. For any integer d ≥ 0 we can
solve the problem in expected

    O(n + d H + 2^(-d) n log₂(n+1))

comparisons. The expectation includes the input. In particular we get
O(n + H log log(n+4)), by taking d = ⌈log₂ log₂(n+1)⌉ for n ≥ 1.
All computation on the graph and the prior is free.

For a menu of L possible orientations there is also an always correct
randomised algorithm with this bound with log₂ L replacing H **on
each order in the menu**, including every way of filling in the
unrequested comparisons. Indeed for every prior on those orders the
theorem gives the average bound. Apply finite minimax to orders versus
exact comparison trees. We can cache comparisons and remove redundant
queries, so only finitely many trees are needed. This step need not
give a practical algorithm.

[Run advice](../boundaries/RUN_ADVICE.md) gets O(n + H) for all cross-colour pairs.
Here even two vertices of the same colour can have completely
different lists of neighbours.

## A batch of guesses

Suppose every vertex has a list of at most 2^k proposed bit strings
for the directions to a specified subset of its neighbours. Return
the matching string, or a miss, at every vertex. This costs
O(n(1+k)) expected comparisons on every order.

At one vertex, put its m distinct candidates in a binary trie in any
fixed coordinate order. For m ≥ 2 follow the child with more leaves
until reaching at most 3m/4 leaves. That subtree still contains more
than 3m/8. Ask whether the actual bits have its prefix. Recurse on
the surviving candidates, rebuilding the trie. Check a final singleton
in full. Empty lists always miss. Either answer retains at most 3m/4
candidates, so three questions at least halve the list.

Each prefix test asks whether some neighbours are all cheaper than
the centre and some are all dearer. The maximum of the first set and
minimum of the second suffice. Skip empty sets. Prepare extrema for
**all branches** of all these trees at once. There are O(n 2^k) sets
since each binary split has two nonempty children. The
[set maxima bound](../../THEORY.md#verification-and-sampling) gives the
claimed cost, including a second call with order reversed. Then make
at most two centre comparisons per test along each actual path.
Only fixed-length strings within each list are used.

## Sampling a list of random variables

For any n jointly distributed variables Z, reveal a uniform b-subset
B of coordinates independent of their values. Then

    E_B ∑_{y outside B} H(Z_y | Z_B) ≤ (n−b)/(b+1) H(Z).

To see this, choose a uniform (b+1)-set and leave out a uniform member.
Within the set, sum the entropy of each member given all the others.
This is at most the joint entropy by the chain rule in any order,
since conditioning on more variables can only reduce entropy on
average. Multiply the average by n−b. No independence between entries
is required.

For each remaining coordinate list the values of posterior mass at
least 2^(-k). There are at most 2^k. Every miss costs more than k
bits of marginal surprise. Thus the expected number of misses is at
most the displayed bound divided by k. We will use this twice, with
each variable a whole star of edges.

## One level

Sort if d = 0 or n < 32. Otherwise put

    a = b = floor(n/32),    k = max(1, ⌈256 H/n⌉).

Choose independent uniform vertex subsets A and B of sizes a and b.
Overlap is harmless. A rectangle S × T means all requested edges with
one end in S and the other in T. Repeated edges count once.

1. **Learn the sample rows.** For every vertex y let Z_y be its
   directions to neighbours in A. Recursively solve A × B. This
   reveals Z_B. Use the batch of guesses on the remaining columns
   with the posterior given just Z_B and the sample identities.
   For the set F of misses recursively solve A × F. We now know
   every edge touching A.
2. **Learn the other rows.** Let W_x be the entire star at x in
   the original graph. We have W_A. Use the batch of guesses for
   x outside A with the posterior given just A and W_A. For the set
   G of misses recursively solve the graph induced by G. Every other
   edge already has at least one endpoint whose answer was checked.

Every recursive call uses depth d−1. The first sampling inequality
applies for each fixed A since B is independent. The second applies
to the original W, regardless of how W_A was obtained. Both joint
entropies are at most H. Hence

    E|F| ≤ 32 H/k,    E|G| ≤ 32 H/k.

The total expected number of vertices in the three children is at most

    (a+b) + (a+E|F|) + E|G| ≤ 3n/32 + 64 H/k ≤ n/2.

The batches cost O(n + H). On a null conditioning event one can
always sort. On any other event a wrong prediction is detected by
the final test, so the algorithm is exact even outside the support.

## Why the three children share one entropy budget

Use the parent prior for designing the two batches as specified above.
For **recursive calls** use the posterior given all earlier reports
at this level. Discard internal traces of comparisons, including
extrema, and keep only the samples, recursive answers and batch results
(strings or misses). Conditional on the samples these reports are
deterministic functions of X. In particular they identify the next
child graph before we need its prior. By the chain rule the sum of
expected conditional entropies of the three child answers is at most
H. This remains true when an edge occurs in more than one call.

Consequently at depth j the expected total vertex count is at most
n/2^j and the expected sum of entropies is at most H. Sum the batch
costs and the constant-size sorts, then pay O(log₂(n+1)) per vertex
at the depth cutoff. This proves the theorem. The same information
can still be charged once at **each depth**. Removing that repetition
would give O(n+H).

## Back to matroids

After preliminary comparisons take the [possible-exchange
graph](../exchanges/SWAP_COMPONENTS.md). Choose **any** subset of its edges meeting
every clique of size q+1. Learn just those directions. Each learned
edge disappears, since its endpoints cannot swap in extensions of
the refined partial order. No new edge can arise. Now
[clique peeling](../boundaries/CLIQUE_PEEL.md) costs at most
(q−1) min(rank,corank) further comparisons.

Thus for fixed q it suffices to prepare, in expected linear comparisons,
such a graph of requests with a menu of exp(O(n/log log(n+4)))
orientations covering the input. Under a prior it suffices to bound
the expected conditional entropy by O(n/log log(n+4)). One can choose
a different preparation for each prior and use minimax at the end.
The requests need not describe consecutive blocks.

This does not follow from the n bits specifying a basis. For example
with no preparation the nontrivial uniform matroid has a complete
possible-exchange graph. For a fixed hitting set of edges, a fixed
orientation leaves at most q choices at each step of a topological
sort (available vertices have no requested edge between them).
Under uniform orders the orientation entropy is therefore at least
log₂(n!) − n log₂ q, even though ordinary selection is linear.
Choosing what to learn adaptively remains essential to this approach.

[Lean](../../LinearMatroid/GraphEntropy.lean) checks the split inequalities,
summation of coordinate bounds, volume contraction and depth budget
in integer units. The probabilistic and algorithmic arguments above
are written proofs.

## Adaptive requests with a pointwise guarantee

A deterministic client can request a graph, inspect the certified
directions, request another graph on different vertices, and so on.
Allow ordinary pair comparisons between requests. Keep the internal
work of a graph query private. Assume the client terminates on every
order. Write V for the sum of the sizes of the vertex sets requested,
counting repetitions, and C for the ordinary comparison count. Let N
be the whole ground-set size.

Before each graph request supply **any** distribution w on its answers
as a function of the history. Write S for the sum of −log₂ w(answer)
along the actual path. For each fixed d one implementation achieves,
on **each input separately**, expected cost

    O(C + (1 + 2^(-d) log₂(N+1)) V + d S).

In particular the ordinary comparisons can steer the requests for
free in the description length. The bound at d = 0 ignores S.

**Proof.** At one request with v vertices, subtract a penalty
K (v + 2^(-d) v log₂(v+1) + d log₂(1/w(answer))) from the cost
of a tree on each order of positive answer mass. Here K is a common
upper-bound constant in the theorem. Against any prior on these
orders some exact tree has nonpositive expected penalised cost,
since cross entropy dominates entropy. Finite minimax gives a mixture
with nonpositive expected penalised cost on every such order at
once. All trees are correct even off support. If d = 0 simply sort.
Apply this separately at each history and sum. For fixed input the
client sees a deterministic path regardless of internal random coins.

For example a menu of L scripts can predict answers, with each script
allowed to read the ordinary comparison outcomes so far. Start with
equal weights and discard each script at its first incorrect graph
prediction. If one survives, S ≤ log₂ L by telescoping the surviving
fractions. Ordinary answers do not discard scripts. Equivalently, under
a prior use the true posterior at each request. The expected S is then
the sum of conditional answer entropies, which can be much smaller
than the entropy of the whole transcript.

## A smaller target than all large cliques

Choose a target set U. For each x in U separately choose either the
primal or the dual. In the chosen direction consider all circuits
through x simultaneously available after some ideal, as in
[mixed peeling](../boundaries/MIXED_PEEL.md). In the dual reverse the comparison
order. It suffices that the comparisons made hit **some pair** in
each such circuit larger than q. The pair need not involve x.

Indeed any ideal of the refined order was an ideal before refinement,
and its available set only shrinks. Restriction creates no circuits,
so a surviving circuit was already on the list. Its members must
still be incomparable, impossible for a hit circuit. Thus each
target has one certificate cost at most q−1. Mixed peeling decides
U in at most (q−1)N more comparisons.

Consequently a sufficient per-minor goal for linear comparisons is
to reach this condition for a constant fraction of the labels at
constant q with V+C = O(N) and S = O(N/log log(N+4)). The client
may switch directions or choose U after seeing the answers, provided
the final condition holds. Contract the decided winners and delete
the decided losers. The linear costs sum geometrically. Constructing
such clients for all matroids remains open.
