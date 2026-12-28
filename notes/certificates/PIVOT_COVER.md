# A linear comparison algorithm for covering improving exchanges

[Flip the covered bits](../sampling/SAMPLED_PARTNERS.md#turn-the-cover-into-a-prediction)
to predict an optimum from a reference basis with at most one
error per covered vertex. A sampled extension predicts stable
survivor sets even with sparse exceptions.

[Nearly minimum covers](PIVOT_DESCENT.md) cost expected linear
comparisons for fixed accuracy. A reference basis whose improving
exchanges have maximum matching size bounded away from full rank
by a constant fraction now suffices for a majority step.

[Uniform first blockers](UNIFORM_BLOCKER.md) cost Θ(n log log n)
expected comparisons in the worst case even on a fan with a fixed
optimum. The cover alone takes expected linear comparisons.

[Priced witnesses](PRICED_WITNESS.md) avoid reporting first
pivots. For public prices the expected bill is at most 1+ε times
the maximum active matching price. Computing many covers together
costs expected O(n plus the sum of minimum cover sizes).

[Ticket covers](TICKET_COVER.md) allow an arbitrary bias between
the two sides at no extra comparison cost. They also give a separate
bound for recovering every first pivot.

Given a graph of proposed comparisons on n labels, call an edge active
if the proposal is wrong. The graph may be directed, with either
direction proposed on different edges. Use the undirected graph H of
errors, breaking weight ties by label. We can also work on copies of
the labels, counting copies in n. Comparisons between copies have
known outcomes under a fixed tie convention.

**Theorem.** In expected O(n) comparisons on each input we can find
a vertex cover C of H with

    E |C| ≤ 2 τ(H),

where τ is minimum vertex cover size. On a bipartite graph with sides
rows and keys, put R and K equal to the covered rows and keys.
Writing ν for maximum matching size, we have

    ν(H)/2 ≤ E |R| = E |K| ≤ ν(H),
    E |R ∩ A| ≤ ν(H restricted to rows A)   for every fixed row set A.

A can depend on the entire true order. It must be fixed before the
algorithm tosses its coins. We never need to know A or either matching
size. A star shows why the size guarantee is in expectation. With
probability 1/n the algorithm covers all n−1 leaves.

## The random scan

Visit vertices in uniform random order. Keep a vertex if still live
and immediately retire it and all its live neighbours. Call the
neighbours it retires its victims. Skip previously retired vertices.
The kept vertices form a maximal independent set, so their complement,
the victims, covers every active edge.

For an edge xy let f(x,y) be the probability that x takes y as a
victim. Interchanging the positions of x and y preserves the scan
before the first of them. If both were live then the earlier takes
the later. Otherwise neither can take the other. Thus

    f(x,y) = f(y,x),       ∑_x f(x,y) = Pr[y is a victim] ≤ 1.

These probabilities are a fractional matching. Its mass is half
the expected cover size and at most τ by charging each edge to one
endpoint of any cover. In the bipartite case the mass equals both
expected side counts. Restricting to edges incident to A gives the
last bound by bipartite matching duality. In particular this works
for the unknown set of labels on which a prediction would be wrong.

## How to skip the expensive part of the scan

Put h = floor(n/2). After h visits, including skips, the expected
number of edges induced by live vertices is at most τ(H).

To see this, fix an edge xy and the relative order of all the other
vertices. There are n(n−1) equally likely ordered positions for x,y.
For the edge to survive, both must come after h and both must stay
live through the first h other vertices. If this is possible, then
in every placement with x in the first h positions and y in the last
n−h, x takes y. Indeed the prefix before x is shorter and both are
still live. Compare the counts

    (n−h)(n−h−1) ≤ h(n−h).

So the survival probability is at most f(x,y) in just one direction.
Sum over edges. No independence of surviving edges is required.

Now implement the scan for n ≥ 2 as follows.

1. Recurse on the first h vertices, using their induced proposals.
2. For each suffix vertex test whether it has any active edge to a
   kept prefix vertex. Split the proposals by direction. Take the
   maximum of the proposed predecessors and the minimum of the
   proposed successors among those kept, ignoring empty lists.
   All these tests together take expected O(n) comparisons by
   [batched extrema](../../THEORY.md#verification-and-sampling).
3. On the surviving suffix, [correct all proposed directions](../batches/BUCKET_GRAPH.md).
   If there are W surviving errors this costs expected O(n + W)
   comparisons, using the weaker linear form of the bucket bound.
   Finish scanning this explicit graph in suffix order for free.

The empty and singleton scans keep everything. Prefix decisions
ignore the suffix. The batch deletes precisely the suffix vertices
already retired. Skipping them cannot change the subsequent scan.
Conditional on the prefix vertex set its order is uniform, so the
recursive comparison bound applies. Use fresh coins in each primitive.
The sole child has half the size and the expected local cost is O(n).
The algorithm returns exactly the random greedy cover on every run.

The algorithm need not know the first pivot responsible for a victim
in step 2. An extremum supplies *some* witness. The fractional matching
calculation concerns the conceptual first pivot only. In particular
this does not give a maximal matching, or the edge-specific reporting
guarantee of [transversal sampling](THRESHOLD_COVER.md).

## Consequences for arbitrary matroids

* Fix a basis B and a partition. Propose b cheaper than x for every
  feasible B−b+x across blocks. If the improving crossing matching
  number is k we now get explicit exceptions of expected size ≤ 2k
  in expected linear comparisons, with no restriction on k.
  Contract covered members of B and delete covered outsiders.
  [The remaining blocks separate](MATCHING_PILOT.md) even under
  further fixings agreeing with B. This does not certify membership
  in the unrestricted optimum.
* For [an unreliable partial order](../repair/ORDER_REPAIR.md) run on the
  original labels, without copies. The minimum deletion distance h
  is exactly τ. The simulated legal order therefore gives a prediction
  with at most 2 E h expected misses. By [shared repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
  it suffices to prepare promises with E h ≤ n/48 on every required
  instance. There is no recursive transversal charge.
* In the [threshold prediction problem](THRESHOLD_COVER.md) take the
  bipartite graph of valid edges (propose the reverse inequality).
  Predict the designated status on R. On two bases of size q, suppose
  preprocessing in expected O(q) comparisons gives

      E ν(H) ≥ q/d,     E ν(H restricted to wrong rows) ≤ q/(384d)

  for a constant d. Conditional on preprocessing, the two side bounds
  apply. The expected [noisy score](NOISY.md) is at least
  q/(2d) − 96q/(384d) = q/(4d). This suffices for the general
  conjecture. The neighbourhood construction is still missing.

## Proof scope

[PivotCover.lean](../../LinearMatroid/PivotCover.lean) verifies scan splitting,
the batch test, independence, existence and uniqueness of the pivot
for each victim, symmetry of the conditional position counts and the
half-prefix inequality. The uniform counting interpretation, summing
over edges, comparison primitives and matroid consequences above are
paper arguments. No bound on total machine time is claimed.

Run `python3 scripts/check_pivot_cover.py` to compare the recursive algorithm
against the direct scan for all 512 labelled three-by-three graphs
and all 720 orders each. It also checks the residual edge bound and
every row subset bound by exact enumeration, using explicit adjacency.

[Capped scans](CAPPED_PIVOT.md) process many graphs together, allowing early overflow and charging the sum of caps inside a logarithm.
