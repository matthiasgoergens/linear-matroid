# Choosing which predictions to keep

[Restricting the rank square](WITNESS_WINDOW.md) shrinks both
witness lists at the same comparison cost. One late column can
separate a zero score guarantee from a linear one.

Guess a basis H by extending the comparisons P made so far to a total
order p and running greedy. Let q be the true cheap-first order, G its
basis, Y the outsiders, r = |H| and n = r + |Y|. We want a large subset
W of H with few mistakes. We can choose W **after** seeing information
about the mistakes, without enumerating subsets or learning all inversions.

## A benchmark that can see the hidden order

Form F by adding to P every arc x → y for x in H and y in Y with
H−x+y a basis, then closing transitively. For each outsider y take two
lists of rows x in H, filtering both by the hidden comparison y < x in q.

* Aᵧ uses [possible exchanges](../exchanges/SWAP_COMPONENTS.md) under P. At some
  legal prefix where both are available, each raises rank alone but
  together they raise it by only one.
* Bᵧ uses strict F predecessors of y.

By the [target injection](../exchanges/EXCHANGE_SATURATION.md#two-maxima-per-outsider-for-a-target-set),
for **every** S ⊆ H, |S − G| is bounded by the number of outsiders
whose two lists both meet S. Different rows can witness the two hits.

For integer k ≥ 1 define

    K = min over L,R ⊆ H of
        |L| + |R| + k · #{y in Y : Aᵧ − L and Bᵧ − R are both nonempty}.

Think of erasing rows from the two tests separately. For each outsider
it suffices to empty either list. The choice can differ between outsiders.
Erasing a row from both tests costs two. Always K ≤ r by taking L = H.

**Theorem.** For 0 < ε ≤ 1, using expected O_{k,ε}(n) further weight
comparisons on every fixed input, we can return W ⊆ H and a number b
with |W − G| ≤ b on every run and

    E[|W| − k b] ≥ r − K − εn.

The benchmark can use the entire unknown order. Only the comparison
count is bounded. Even constructing the public possible-exchange lists
by enumeration can take exponential time.

## Paying for one compulsory copy

Make two unit-cost copies of each row and two cost-k copies cᵧ,dᵧ
of each outsider. Draw the following path for each pair of witnesses,
including the middle edge even when there are no witnesses and each
outer edge independently of the other list.

    left row x  —  cᵧ  —  dᵧ  —  right row z
                 Aᵧ          Bᵧ

The graph is bipartite with left rows and d copies on one side.
Its outer edges are precisely wrong public comparison proposals
(row before outsider). The middle edge is always present. Give both
copies the same key and propose the opposite of their public tie break.

Write L,R,C,D for the four selected sets of a vertex cover. Each
outsider pays at least once. The total cost is exactly

    k|Y| + |L| + |R| + k|C ∩ D|.

For fixed L,R an uncovered row forces the adjacent outsider copy.
Where neither copy is forced, choose just one. Thus the minimum cost
is exactly k|Y| + K. Conversely for **any** cover take W = H − (L ∪ R)
and b = |C ∩ D|. Every outsider hitting W on both lists pays twice,
so the target injection gives |W − G| ≤ b. Hence

    |W| − k b ≥ r + k|Y| − cover cost.

Apply the [bipartite comparison cover algorithm](PIVOT_DESCENT.md)
with relative tolerance η = ε/k. Replace each cost-k vertex by k
twins and each edge by all edges between its endpoint groups. Select
a group exactly when all its twins were selected. This covers every
edge since two omitted twins could not be adjacent. Cost cannot
increase and any original cover lifts at equal cost. Use a consistent
public ordering of copies of one label. With at most 2kn vertices the
expected comparison count is O(kn η⁻² log(2/η)). The optimum is at
most k|Y| + r ≤ kn, so the expected excess is at most εn, as required.

## The obstruction is a packing

Equivalently K counts the maximum number of triples (x,y,z) with
x in Aᵧ and z in Bᵧ, each first row used once at most, each last
row used once at most and each outsider used at most k times.
A label can appear in both row roles. Indeed, send flow from a source
through first rows, outsiders and last rows to a sink. Split each vertex
into an input and output with capacity 1,k,1 respectively and use
capacity r+1 elsewhere. An integral flow decomposes into these triples.
A minimum cut only removes vertex capacities, and after deleting rows
L,R precisely the outsiders with both lists surviving must be removed.
Integral max-flow min-cut gives the claim.

Thus one sufficient preparation for [general optimisation](NOISY.md)
on two disjoint bases (n = 2r) is to spend expected O(n) comparisons
producing P,p with E[K] ≤ (1−δ)r at k = 96 for a fixed δ > 0.
Condition on the preparation and take ε = δ/4. The expected score is
at least δr/2. Finding such a preparation in general remains open.
The packing only obstructs this particular guarantee.

## A binary separation

For a ≥ 2 use the coordinate basis H with rows

    E = e₁,…,e₃ₐ       g₁,…,gₐ       f₁,…,fₐ₋₁.

Take these outsiders over GF(2), with distinct labels even for copies.

    zᵢ = gᵢ                         (1 ≤ i ≤ a)
    y₀ = sum of all e and g rows
    yⱼ = y₀ + fⱼ                    (1 ≤ j < a)
    wᵢ = eᵢ₊₁                       (1 ≤ i < 3a)

They too form a basis. The z and w columns supply every g and all
but the first e, then y₀ supplies e₁ and the other y columns supply
the f rows. Let P require only y₀ before every other y. Guess H first.
The true order by groups, increasing indices within each, is

    z, y₀, remaining y, E, w, g, f.

Exactly one row of E loses, the last. Modulo the z and y columns the
only dependence on E is the sum of all its rows.

**Either test on its own gives zero guaranteed score** for k ≥ 4
using the analogous single-list objective. Assign each row to an
active outsider with congestion at most four. Then erasing any rows
leaves at least one hit per four remaining rows.

* For A assign three e rows and gᵢ to each zᵢ, and fⱼ to yⱼ.
  For any e and zᵢ contract y₀, all other e rows and all g rows
  except gᵢ. This is a legal prefix making the pair parallel nonloops.
  The gᵢ pair is already parallel and the fⱼ pair works after y₀.
* For B assign three e rows to each y including y₀, gᵢ to zᵢ and
  fⱼ to yⱼ. All are direct fundamental arcs reversed by q.

**Together K = 2a−1 + min(k,3a).** Erase the f rows from A and the
g rows from B. No z has another F predecessor. Each yⱼ for j > 0
can only exchange with fⱼ because y₀ must already be present, and
no other column besides yⱼ and fⱼ has that coordinate. Each w comes
after its only F predecessor. Only y₀ survives, certifying at most one
error on all 3a rows of E. Alternatively erase H from A. For equality
pack (gᵢ,zᵢ,gᵢ), (fⱼ,yⱼ,fⱼ) and min(k,3a) triples (e,y₀,e) with
distinct e. For the latter contract all other e and all g rows.

At k = 96 the joint guarantee before approximation is 3a−96.
This separates the two objectives even on a union of two bases.
It says nothing about the difficulty of solving the example by other means.

## Verification

[Lean](../../LinearMatroid/WitnessCut.lean) proves the cover construction
for fixed deletions, the compulsory payment identity and the score
inequality from the rank-based target injection. Use xs = H, ys = Y
without repetitions and extend C,D by true off Y. The order preservation
and maximum-score hypotheses are as in the target proof. The comparison
algorithm, flow interpretation and family above are paper arguments.
[Finite checks](../../scripts/check_witness_cut.py) test the cover reduction and
the binary witnesses.
