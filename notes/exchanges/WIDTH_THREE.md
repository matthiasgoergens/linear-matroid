# Delete at most 19m/100 vertices to leave treewidth three

**Lemma.** Every finite simple graph with m edges has an induced
subgraph of treewidth at most three obtained by deleting at most
⌊19m/100⌋ vertices. The proof gives a deletion set and an elimination
order. It applies to arbitrary graphs, including the bipartite graphs
used for [five increasing path covers](../rivals/FIVE_PATHS.md).

Two points of comparison with the literature help explain the proof.

* Borradaile, Eppstein and Zhu, [Planar Induced Subgraphs of Sparse
  Graphs](https://arxiv.org/pdf/1408.5939), Sections 4–5, give m/5
  deletions to treewidth two and a bound of m/5.2174 for a planar
  induced subgraph whose construction also gives treewidth at most
  three. Here we make no planarity claim.
* Scott and Sorkin, [Linear-Programming Design and Analysis
  of Fast Algorithms for Max 2-CSP](https://people.maths.ox.ac.uk/scott/Papers/faster.pdf),
  Lemma 7, obtain the coefficient 19/100 with an additive constant
  for **depth** in a reduction tree. Bounding a root-to-leaf path
  alone does not pay for deletions in all children. Below every
  nonempty reduced component keeps a small reserve. When a step
  creates two or more children their combined reserves cover even
  the most expensive transition.

These are related bounds. We have not established priority for the
induced-subgraph statement.

## The moves

Reduce vertices of degree at most two for free. Remove the vertex,
joining its two neighbours if it has two and they are nonadjacent.
Keep the graph simple. These moves never increase any surviving
degree and preserve connectivity among surviving vertices of a
component. Keep all freely removed vertices in the eventual answer.

Handle each remaining connected component separately. Its minimum
degree is at least three. Stop on at most four vertices, or on five
vertices unless the component is complete. A noncomplete five-vertex
graph has an elimination order of width at most three by starting
with an endpoint of a missing edge and filling its neighbourhood.

In a nonterminal component delete one vertex of maximum degree d.
When the graph is irregular, choose one with a neighbour of degree
less than d. Such a vertex exists by connectivity. Pay for this
deletion. Reduce freely again and recurse on every nonempty component.

To check the width, omit all paid vertices from the original graph.
Replay the free reductions in order, then the terminal orders within
the remaining components. At every step the current filled graph is
a subgraph of the one seen in the algorithm on the same surviving
vertices. Indeed removing a future paid vertex in advance can only
omit edges and prevent fills. Thus every free elimination has at
most two later neighbours and the terminal eliminations at most
three. This is a width-three certificate on the induced graph.
In particular the inserted edges are only used to construct that
certificate.

## The account

Assign a vertex of current degree i weight w(i).

| i | 0,1,2 | 3 | 4 | 5 | ≥6 |
|---|---:|---:|---:|---:|---:|
| w(i) | 0 | 10 | 15 | 19 | 3i+4 |
| w(i) − w(i−1) for i ≥ 3 | | 10 | 5 | 4 | 3 |

Write W for total weight. Free steps cannot increase W. For each
connected reduced component define its reserve R by this table.

| Maximum d | Irregular B(d) | Regular R | Difference b(d) |
|---|---:|---:|---:|
| 3 | 12 | 12 | 0 |
| 4 | 12 | 7 | 5 |
| 5 | 7 | 6 | 1 |
| ≥6 | 6 | 6 | 0 |

Every component satisfies 6 ≤ R ≤ 12 and W ≥ 40. We claim that
40 times the **total** number of paid deletions below a component
including its own deletion is at most W − R. This holds at a stop.

Suppose a paid move produces reduced components C. Write W', R'
for the sums of their weights and reserves. It suffices to prove

    W − W' + R' ≥ 40 + R.                                     (1)

Let Δ(i) = w(i) − w(i−1). The immediate loss from deleting a
maximum-degree vertex and lowering all d neighbours is at least

    w(d) + d Δ(d) ≥ 40 − b(d).

For d = 3,4,5,6 the left side is 40,35,39,40 respectively. For an
irregular component at least one neighbour pays an additional b(d)
by the choice of vertex. Thus in every case

    W − W' + B(d) ≥ 40 + R.                                   (2)

* **Several children.** R' ≥ 12 ≥ B(d).
* **One child of smaller maximum, or an irregular child.** The table
  gives R' ≥ B(d) since the maximum cannot increase.
* **One regular child of the same maximum.** None of the d neighbours
  survived, because each immediately lost a degree. Thus W − W'
  is at least w(d) + 10d. At d ≥ 4 this is at least 55, enough
  even without R'. At d = 3 the loss is at least 40 and R' = R.
* **No child.** A nonterminal component has at least six vertices
  or is a five-clique. Hence W ≥ 60 and W' = 0.

This proves (1) in every case. Summing the inductive estimate over
all initial reduced components, dropping the reserves and using
5w(i) ≤ 19i gives

    40 · deletions ≤ W_initial ≤ (19/5) · 2m.

The maximum weight per incident edge is attained at degree five.
The reserve is necessary for this particular proof because on a
four-regular graph the first deletion might spend 40 while losing
only 35 in vertex weights.

## Checks

[Lean](../../LinearMatroid/FivePaths.lean) verifies the weight inequalities,
the case split (1), the induction over a work list of components and
the 19/100 bound given the handshake identity and local transition
certificates. A certificate records neighbour degrees, the lower
neighbour in the irregular case, degree and mass bounds for children,
and the stronger loss when all neighbours vanish. The construction
of those certificates from graphs and the treewidth argument are
written proofs.

The [checker](../../scripts/check_five_paths.py) runs the graph algorithm
and independently replays the width certificate on the original
induced graph. It covers every labelled simple graph on six vertices,
every labelled 4-by-4 bipartite graph, five hubs splitting into regular
components and 2,000 seeded larger graphs. It checks (1) locally as
well as the final bound.
