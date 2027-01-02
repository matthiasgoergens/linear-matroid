# Acyclic incidence forces the one-sided Hall bound

[Branch reuse](HALL_LOOP.md) gives a further obstruction when there is exactly one cycle.

Fix the [one-sided Hall test](HALL_TWO.md) S ⊆ G−H. The first answer
order A extends the public order P. The second order p has basis H.
Let T = G−S and X = H−N(S). A column x in X has no possible exchange
with an S label that precedes x in A and follows it in p.

Draw a bipartite graph with one vertex per column x in X and one per
winner t in T. Join x to all its weak A-ancestors in T, denoted B(x).
Use distinct copies of the two sides even when labels coincide.

**Theorem.** If the graph is a forest, there is an injection of X
into T along its edges. In particular |N(S)| ≥ |S|. This includes
arbitrarily long paths and branching trees.

More generally if removing k **columns** leaves a forest then
|N(S)| ≥ |S|−k. A uniform bound k over Hall tests therefore costs at
most k missing partners in the original one-sided matching, by adding
k dummy partners. The two matchings here play different roles. The
auxiliary injection is used only for counting.

## Reduce to a tree of columns

Suppose the auxiliary injection fails. Take a minimal deficient set
of columns and its neighbours. It has one more column than winners,
is connected and every winner has degree at least two. Indeed deleting
any column must leave at least as many neighbours as remaining columns.
By the tree edge count every winner has degree exactly two. The winners
are an antichain in A, since if t precedes u both neighbours of u would
also touch t, making a four-cycle. Contract the picture by drawing each
winner as an edge between its two columns.

Write ↓v for a weak A-downset and Iᵥ for its strict part. Put

    Rₓ = {i in Iₓ : i precedes x in p}.

This is a P-ideal containing all public predecessors of x. For each
column x choose an inclusion-minimal Dₓ ⊆ B(x) satisfying

    x ∈ cl(Rₓ ∪ Jₓ),      Jₓ = ⋃ {↓t : t in Dₓ}.              (1)

The whole B(x) works. If x wins in G it belongs to T, and its only
neighbour is itself by the antichain property. Otherwise adjoining
all of Iₓ would span x. After adjoining the downsets of B(x), no
remaining insertion in A order can kill x. Such a trigger would raise
rank even over the growing set and so win in G. It would then have
to be in S. Being absent from Rₓ it follows x in p, and the rank
drop exhibits a possible exchange over the running P-ideal. This
contradicts x in X. Each Dₓ is nonempty since x wins in p.

Delete unused incidences, retaining all columns. There are still more
columns than winners, so take another minimal deficient set. Again
each retained winner has degree two and its two neighbours are exactly
its original neighbours. The result is a tree with edges Dₓ at each
column x. A discarded edge of the original tree cannot have both ends
in this tree. This last fact matters when using the *full* downsets
rather than just the selected incidences.

## A scan at every vertex

Root this tree at the column latest in p. For each x let

    Eₓ = Rₓ ∪ ⋃ {Rᵧ ∪ {y} : y a proper descendant in the rooted tree}.

Tree descent here has no relation to A precedence. Each Eₓ is a
P-ideal. We show below that x is live over Eₓ, so in particular it
is absent and available. That claim at the root follows immediately
from the choice of root.

Scan Jₓ in an A-extension starting with Jₓ. At a nonroot x with
incoming edge t, start specifically with Iₜ then t. By (1) some
insertion kills x. Denote the first such label by s and the running
set just before it by Wₓ(s), the union of Eₓ and the scan prefix.

The label s raises rank over Wₓ(s) and fails to raise rank after
x is added to Wₓ(s), by the rank square. In particular s wins in G.
If it were in S it would witness a forbidden partner by the same
argument as above. Thus s is an incident edge in Dₓ, since the only
T labels in Jₓ are Dₓ itself. This includes the possible step s = x.

**Two ends cannot choose the same edge.** If s joins parent x to
child y, then

    Wᵧ(s) ∪ {y} = Eᵧ ∪ Iₛ ∪ {y} ⊆ Wₓ(s).

The parent scan contains Iₛ before s and the parent seed contains
Eᵧ and y. A gain for s over the right side is incompatible with
zero gain on the left. But every vertex has chosen one edge, and a
tree has fewer edges than vertices. This proves the contradiction.

## Why a nonroot starts live

Let t be its incoming edge and U the union of ↓y over all proper
tree descendants y of x. The full incidence tree guarantees

    T ∩ ↓x ∩ U ⊆ Dₓ − {t}.                                    (2)

Indeed any shared winner would itself join x to that descendant in
the original tree. This must be their direct child edge since the
retained tree already connects them. In particular x is outside U,
since t weakly precedes x and cannot weakly precede any proper
tree descendant.

Minimality in (1) makes x live after adjoining to Rₓ the downsets
of Dₓ−{t}. We can also adjoin ↓x ∩ U. This ideal adds no further
T winner by (2), so a first trigger would again be a forbidden S
partner. Thus x is live over F = Rₓ ∪ (↓x ∩ U).

It remains live over F ∪ U. To see this, take an A-extension q
starting with U, with the intersection ↓x ∩ U first. Form r by
stably moving ↓x to the front. Both orders give G. If scanning U
in q order over F kills x, the trigger z lies outside ↓x and wins
in q. Its strict r-prefix contains F, x and the previous scan
prefix. Since the trigger is spanned after x is added, it loses
in r, a contradiction. Finally Eₓ ⊆ F ∪ U gives the claim.

## Formal scope and remaining issue

[HallForest.lean](../../LinearMatroid/HallForest.lean) proves the
two-order gain lemma (`lift`), obtains a trigger with both rank
inequalities and proves recursive descent (`descent`) from valid
scans and the prefix inclusions. The reductions to a tree, the
choice of minimal downsets and construction of the scans from
the graph are written arguments.

The unrestricted one-sided conjecture remains open. A cycle can
break (2) by letting an incoming winner also occur deep in the
subtree. Even with valid scans, a cycle could allow all vertices
to choose distinct incident edges. The theorem complements the
[earlier swap obstruction](HALL_SWITCH.md), which uses possible
dot positions instead of weak ancestors.
