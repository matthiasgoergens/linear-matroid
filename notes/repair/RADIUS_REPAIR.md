# From a comparison graph at each accuracy to exact optimisation

[Learning overlapping hidden partitions](../adaptive-tests/ADAPTIVE_BALLS.md) gives
expected **linear comparisons** for sparse transversal presentations
and sparse directed linkage networks, even with exponential growth.
The proof uses symmetric exchanges and free structural computation.

[Optimising the schedule](../adaptive-tests/RADIUS_SCHEDULE.md) gives matching upper
and lower estimates for the stopped recurrence and widens the graph
growth condition for expected linear comparisons.

[Stopping early](../adaptive-tests/ROUTE_TOLL.md) gives n · 2^O(√log₂(2H)) expected
comparisons for sparse matching and linkage networks, H = 1 + log* n.
This permits exponential growth and unbounded degrees.

[Switch networks](../adaptive-tests/BUTTERFLY.md) force exponential comparison graphs
at every growing accuracy scale up to order log n, even after a
small linear comparison budget. This holds for sparse job assignments
and simple subcubic spanning trees.

There is a way to use short exchange paths without assuming they
stay short relative to the size of a minor. The trick is to choose
both the search radius and the sampling rate by **recursion depth**.
The graphs can be chosen once on the original ground set.

**Theorem.** Fix a matroid on n labels. Write G(P) for the greedy
minimum basis in strict order P. For each integer t ≥ 2 suppose a
public undirected graph D(t) on the labels satisfies

    P,Q agree on D(t)  ⇒  |G(P) △ G(Q)| ≤ C n/t,
    |E(D(t))| ≤ n · 2^f(t).

For any fixed 0 ≤ α < 1, f(t) = O(t^α) suffices for **exact expected
O(n) comparisons on every input**. Even the following larger envelope
suffices, with logarithms to base two,

    f(t) = O(1 + t / 2^(7√log t)).

No nestedness, metric or representation assumption is needed. The
graphs can be found by exhaustive unweighted search. One can always
use the complete graph for sufficiently large t. Fixed constants are
uniform over a family. Structural and computational costs can be high.

For instance this gives a result for transversal matroids and their
duals with a growth condition on the job-slot graph. It also gives
a bound for arbitrary node-disjoint linkage presentations below.
Prices are on the selectable labels. In all applications one may
first take arbitrary minors. The size parameter in the linear bound
is the original size.

## A forecast on any minor from the original graph

Write the minor as (M/A)|U. Put A first in a fixed order, U next,
then the deleted labels in a fixed order. Greedy on U sees the span
of A and exactly the cheaper labels of U, so its membership bits
agree with the minor. All edges with an endpoint outside U
have fixed directions. Consequently
the **absolute** C n/t error budget still applies on every minor,
including minors selected adaptively.

On m live labels learn the induced graph's directions by
[batched set maxima](../batches/BUCKET_GRAPH.md) on two-element sets. Its
expected cost on a fixed order is

    O(m (1 + f(t) + log(n/m))).

Off-graph comparisons are allowed. Predict the optimum of any
completion of these directions, at no further comparison cost.
The guarantee applies to every possible choice of completion.
We only need the induced graph and never compare against a label
that disappeared from the problem.

## Paying for repeated errors

Absorb the constant in the error bound by using D(⌈max(1,C)t⌉).
This changes only the constant of the displayed envelope. In a call
at depth d starting at zero set

    s_d = 2^(−d²),   p_d = 2^(−2d−3),   t_d = 2^((d+3)²).

Predict as above at t_d. Use the [four corners](SQUARE_REPAIR.md#four-corners)
with rate p_d, recursively solving only their live minors, each with
a fresh prediction. In brief, sample the predicted winners and losers
independently. Contract unsampled predicted winners and delete unsampled
predicted losers for the first solve. Release each side separately
for the next two solves, then both for the last solve. On each arrow
filter against the preceding answer, in the reversed dual for releasing
winners. The four filters together cost expected O(m) comparisons.

If k prediction bits are wrong the conditional expected sum of the
four child sizes is at most 2p_d m + 2k/p_d. Importantly this holds
even for biased samples and even when the predictor on a child is
unrelated to its parent's. Put V_d equal to the expected total live
size at depth d. There are at most 4^d calls. Hence V_d ≤ n s_d by
induction, since

    V_{d+1} ≤ 2p_d V_d + 2 · 4^d n / (p_d t_d),
    2p_d s_d = s_{d+1}/2,
    2 · 4^d / (p_d t_d) = s_{d+1}/16.

Stop at the first depth with t_d > n and use the graph prediction
there as the exact answer by integrality. Skip empty calls. A child
can have the full parent size. The depth cutoff makes correctness
ordinary finite backward induction. For the expectation calculation
the dependent corner sizes can equivalently be defined using their
unique mathematical answers before running the child solvers.

The f term costs O(n) in total because

    s_d t_d / 2^(7√log t_d) = 2^(−d−12).

For the density surcharge use m log(n/m) = O(√(nm)). Cauchy–Schwarz
over calls then expectation bounds its cost at depth d by
O(n 2^d √s_d), summable too. These estimates prove the theorem.
For power growth one can instead use geometric shrinkage with a
sufficiently small constant sampling rate.

## An application to matching and linkage networks

Suppose a bipartite graph has jobs on the left and selectable slots
on the right, and all jobs can be matched at once. Bases are the
sets of occupied slots in such matchings. For any P,Q superpose full
assignments to G(P), G(Q), cancelling common edges. Every job has
degree zero or two. The paths have disjoint vertices and their
endpoints pair up precisely the different slots. Toggling a path
is feasible from either assignment, so its endpoints must be ordered
oppositely by P and Q. Thus if P,Q agree on all slot pairs at
undirected distance ≤ t, every path uses more than t edges. There
are at most 2n edges altogether, giving at most 4n/t different bits.

In particular **expected linear comparisons suffice if the number
of slot pairs at distance ≤ t is at most n · 2^O(t^α)** for fixed
α < 1. Aggregate growth suffices. Polynomial growth in a fixed
dimensional grid is an example. The result allows very uneven
incidence degrees. Reversing orders and complementing gives the
same statement on the dual.

More generally put the slots in a directed graph on N vertices
with a set T of exits. A basis consists of |T| distinct starts
linkable to T by vertex-disjoint directed paths, allowing length zero.
Assume a full linkage exists. Make a job for each nonexit v, eligible
at v and at every successor of v. A linkage gives an assignment to
the complement of its starts. Use the next vertex on each path and
let unused nonexits take themselves. Conversely an assignment gives
the directed paths starting at unoccupied vertices by following
assigned edges to exits. No such path can enter a cycle by injectivity.
Unoccupied exits use length zero. Hence this is exactly the dual
matching model. A job step between two slots projects to at most
two undirected edges through its owner. Total endpoint distance
is at most 2N. The same growth test on the underlying graph gives
O(N) expected comparisons, including restrictions, contractions,
and duals. No graph growth condition needs checking after elimination.

The argument extends to other matroids with a public cost on each
label pair. It suffices that for each two orders there is an
[inversion matching](../exchanges/INVERSION_MATCH.md) of total cost O(n), and
the number of pairs of cost ≤ t satisfies the growth bound. No
triangle inequality is used. For the [interval question](../trees/LANDMARKS.md)
the obstacle is that a single broad job already makes distance two
dense, even if the resulting matroid is easy.

## Hubs and very long windows

One can **discard a different set of O(n/t) vertices at each scale**
before counting pairs within distance t in the job-slot graph.
At most one alternating path uses each discarded vertex. Pay two
additional error bits per such path. Every other path is available
in the pruned graph with its length unchanged. In particular a job
spanning every slot need not spoil the estimate, even when the other
jobs form an unrelated network. The same rule works on the directed
linkage network. Discarding a vertex there removes both its slot
and its job copy, so pay for at most two alternating paths.

For example, on a line suppose job i has a window of length l_i and

    Σ_i (log₂(1+l_i))^(1+δ) ≤ Cn

for any fixed δ > 0. Put α = 1/(1+δ). Discard jobs with length
above 2^(t^α). There are at most Cn/t. Any two slots reached in t
steps of the remaining graph are within t · 2^(t^α) positions.
This proves the power growth condition, with arbitrary crossings
among the remaining windows. For this application a sharper direct
argument works. Superpose assignments for two answers and charge
each paired distance to the sum of lengths of jobs along its path.
The total of the (1+δ)-powers of the logarithms of paired distances
is O(n), since for p = 1+δ and positive integers a_i,

    (log₂(1+Σ a_i))^p  ≤  (log₂(1+k) + max_i log₂(1+a_i))^p
                     ≤  O_p(k + Σ (log₂(1+a_i))^p),

where the left side means the p-th power of the logarithm and k
counts the terms. No order of jobs needs to be computed.

## Limits

Exponential ball growth gives f(t) = O(t) by this method, which
the summation does not cover. Also fixed graphs cannot solve all
matroids this way. On the [binary cube mixture](../lower-bounds/CUBE_ENTROPY.md)
choose t a sufficiently large constant. A linear-size graph would
give a small-error prediction from O(n) orientation bits, contradicting
that example. A generalisation will have to allow some adaptivity or
different tests.

[Lean](../../LinearMatroid/RadiusRepair.lean) checks the prefix lifting,
agreement transfer, counting disjoint long routes and the three
exponential identities. The reduction, linkage correspondence and
total expected cost are written proofs.

[Finite checks](../../scripts/check_radius_repair.py) compare linkage by explicit
disjoint paths with eligibility of the complementary slot set on all
loopless four-vertex directed graphs, exit sets and equally sized
start sets. They also check the depth identities in rational arithmetic.
They do not run the recursive solver.
