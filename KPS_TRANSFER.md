# What the deterministic linear MST proof gives for matroids

Branch `wild-labels`. Khanna, Putterman and Song (arXiv:2611.31187,
23 Nov 2026, unreviewed preprint; "KPS" below) claim that the
deterministic comparison complexity of minimum spanning tree is O(m)
for every graph. A companion preprint by Bosagh Zadeh
(arXiv:2611.40522) gives constants. This note records what transfers
to arbitrary matroids in our model (matroid known, structure free,
only weight comparisons cost; n elements, rank r).

Status of what follows. Both papers were read in full by a referee
agent from extracted text (formulae slightly garbled). Statements
marked *verified* were checked against the text; *inference* is ours
and is not in either paper. Nothing here is formalised.

## Bottom line

KPS's new ingredient is a deterministic replacement for the
Karger–Klein–Tarjan sampling filter. It is quantitatively weaker than
that filter and only works at very large density, which graphs reach
by Borůvka contraction. For arbitrary matroids at balanced rank it
contributes nothing. Since randomisation is acceptable to us, and
sampling already reduces everything to n/8 ≤ r ≤ 7n/8 with O(n)
expected overhead, the paper does not move our open case.

Confidence in this conclusion: high. It would be wrong if KPS's
certificate had sublinear leftover at r = n/2; it cannot, because the
leftover F ∪ U(F) contains the optimal basis and so has at least r
elements (see section 3).

## 1. The KPS argument (verified)

**Certificate lemma (their 1.2 = 3.1).** For a multigraph with n
vertices and m edges and any constant ε > 0, a deterministic procedure
outputs a forest F, making O_ε(m) comparisons outside exact calls on
edge sets E_i, with

    |F| + |U(F)| + Σ|E_i| ≤ εm + C_ε √(nm),

where U(F) is the set of edges not *supported* by F, and e = (u,v) is
supported when F restricted to weights ≤ w(e) connects u and v.

**Algorithm.** k Borůvka steps (vertex count down by 2^k); certificate
with ε = 1/8; find U(F) by Komlós in O(m); recurse on F ∪ U(F), of
size at most m/2. So T(m) ≤ Σ T(m_i) + O(m).

**Find and project.** Each vertex may hold a *spoke*, an incident
edge to a *portal*. An edge either goes into a batch (find) or is
projected to the pair of portals of its ends and handed to a child
call on the portals (project). A batch declares, per vertex, the k
lightest admissible representatives of its neighbour groups, adds
them to F by an exact call, and picks at most 2n/r new portals as a
greedy hitting set. The *preferred action* of an edge depends only on
the order among spokes and forest edges, never on its own weight.

**Derandomisation.** Each edge is assigned one of t² rounds; at most
2t of them are bad for it under any history. The number of histories
is small (log = O(t² √(mn))) because, by a lemma of Fredman, m subsets
of an n-set have at most C(n+m−1, m) distinct maxima vectors over all
orders. A random schedule has E 2^{bad} ≤ e^{2m/t} per history, so a
union bound gives one schedule good for every history. The schedule
is found by enumeration, at no comparison cost. Uniform time comes
only from the Pettie–Ramachandran translation.

No fatal error was found in a re-derivation of the lemmas; confidence
that the certificate argument is sound as written about 75%. Minor
gaps: self-loops after contraction are not removed; one step of the
batch lemma is terse; exact calls at depth are on projected
multigraphs.

## 2. What is matroid-generic (inference)

- Supportedness is F-lightness: e lies in the closure of the elements
  of F no heavier than e. F ∪ U(F) contains the optimum. The outer
  recursion is generic given a verification bound.
- The counting lemma, the fixed-schedule lemma and the estimation by a
  small sample have no graph content. With fundamental circuits in
  place of tree paths the preference becomes "the maximum of
  Σ_e ∪ (C(F,e) − e) lies in Σ_e", and the history count becomes
  e^{O(t² r log(n/r))}.
- Lifting is generic in contraction form. Let Σ ⊔ T₀ be a basis and
  Σ_g = C(Σ ∪ T₀, g) ∩ Σ. Every circuit C satisfies
  C ∩ Σ ⊆ ⋃_{g ∈ C − Σ} Σ_g. Hence if e is spanned in M / Σ by
  admissible elements no heavier than e, it is spanned in M by them
  together with the elements of Σ up to max(w(e), max Σ_e). Endpoints
  are needed for locality (|Σ_e| = 2), not for correctness.

## 3. What is not, and why the density boost is essential

1. **Borůvka** needs a family of cocircuits of total size O(n)
   certifying Ω(r) basis elements. With cogirth Θ(n) one cut step
   costs Θ(n) comparisons per unit of rank.
2. **Portals by hitting set.** A spoke at site b must lie in the
   closure of P + b. If every element has full support in every basis
   (uniform matroids, good codes) this forces |P| ≥ r − 1 and nothing
   can be projected.
3. **Cost of find** is Σ_e |supp(e)| rather than 2|B|.
4. **Bound.** All four sources of the C√(nm) term are really
   poly(1/ε)·n·log(2 + m/n); for a matroid this reads
   εn + C_ε r log(2 + n/r). And always |F| + |U(F)| ≥ r. So at r = n/2
   no certificate of this kind has sublinear leftover, and the best
   one could hope for is |U(F)| ≤ εn, which KPS does not give there.
   The constant C_ε is at least about 64·(16/ε)⁷.

The cleanest matroid on which every part fails at once: the binary
matroid of an asymptotically good [n, n/2] code with good dual (girth
and cogirth Θ(n), every element of support Θ(n) in every basis).

## 4. What might be provable by their method

- *Frame matroids* (a representation with at most two nonzeros per
  column: graphic, signed-graphic, bicircular, gain-graphic), their
  duals and direct sums: deterministic O(n). Two changes are needed:
  keep two non-parallel representatives per neighbour group, and
  replace "same portal ⇒ find" by "find iff e is spanned by F up to
  p(e)". Confidence about 65%, conditional on KPS.
- An abstract certificate lemma for any matroid given a *find oracle*:
  after deleting few elements, almost all of the optimum is certified
  by fundamental cocircuits of one common basis. No such oracle is
  known in general; this is a "robust Borůvka" and is the same thing
  our local-certificate barrier (`COVERS.md`) says is missing.

## 5. The companion paper (verified)

- 1.641m < X < 5.824m for the optimal deterministic comparison count
  on graphs with m edges, for large m.
- Duality: reverse the order, solve M, complement. So the bounds hold
  for cographic matroids.
- A rationally representable matroid on m elements needs more than
  1.99m comparisons: a paving matroid with circuit-hyperplanes, where
  an r-set is dependent iff its labels sum to a fixed s. These
  matroids are still linear by selection, so this bounds the constant
  only.
- Their leaf-counting lemma (D ≥ m − L − J + log₂ W for W witnesses
  with ≤ J useful bands and ≤ L keys outside) is matroid-generic as
  written, with "band" read as a minor and "cycle linkage" as
  connectivity (inference).
- Their own remark: "A general matroid has fundamental circuits but
  supplies no such endpoints, so extending that bound would require a
  further argument."

## 6. Consequences for our programme

1. The balanced case stays open and is exactly where both KKT and KPS
   stop.
2. The fixed-schedule argument (few maxima vectors, exponential
   moment, union bound over histories) is a candidate replacement for
   finite minimax wherever our chain has a random assignment whose
   failure depends only on an order among few reference elements.
3. Good-code binary matroids are a sharper test family than random
   binary two-basis matroids for any proposed step: no small circuits,
   no small cocircuits, no sparse supports.
