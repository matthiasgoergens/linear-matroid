# Antichain transcripts are worth exactly a minor, and expanders cost n log n in the tree measure

Status: hand proofs by an independent reviewer, with brute-force
checks at small n. Nothing here is formalised in Lean. Confidence is
stated per claim. This answers the first question in Codex's
"Independent cuts" message: a short transcript that forces large
total range for every tree.

**It is not a lower bound for the problem.** It is a lower bound for
one sufficient condition, the tree cost of
[CHAIN_RANGE](CHAIN_RANGE.md), on specific transcripts.

## Setting

M is a known matroid on n labels and P a partial order of known
comparisons. R_P(A) is the maximum minus the minimum number of greedy
winners in A over linear extensions of P. For a full binary tree T on
the labels,

    cost(M,P) = min over T of Σ_{A node of T, A ≠ root} R_P(A).

CHAIN_RANGE finishes deterministically within cost(M,P) further
comparisons. With P empty, R(A) = λ(A) = r(A) + r(E−A) − r(E).

## Antichain lemma (~95%, brute-forced)

Let U contain all unsettled labels and let P restricted to U be an
antichain. Let W and D be the settled winners and losers. Then for
every A

    R_P(A) = λ_{(M/W)\D}(A ∩ U),   so   cost(M,P) = cost((M/W)\D, ∅).

*Proof.* Every linear order of U is compatible with P. In any
extension the greedy basis is W plus the minimum basis of (M/W)\D in
the induced order, so every basis of the minor occurs. The range of
|B ∩ A'| over bases is r(A') − (r(U) − r(U−A')) = λ(A'). For the cost,
hang settled labels as a comb above a tree on U.

**Moral.** A preparation that leaves the unsettled labels an antichain
is worth exactly "pass to the minor". To help the tree method a
preparation must create comparabilities among unsettled labels, as the
median pivot does for U(n/2,n).

## Borůvka rounds (exact)

After k Borůvka rounds on a graph, with forest F_k and
inter-component edges E_k, every transcript relation has an F_k edge
on its lower side. Hence E_k is an antichain and

    R_P(A) = λ_{M/F_k}(A ∩ E_k).

Checked over all linear extensions and all A on 44 instances with
n ≤ 14.

## Expanders have connectivity proportional to the smaller side (~90%)

Let G be simple and 3-connected with maximum degree d and vertex
expansion α. Then for every edge set A with complement B

    λ(A) ≥ c·min(|A|,|B|),     c = α / (3d(1+α)).

*Identity.* λ(A) = 1 + ½ Σ_X (b_X − 2), over connected components X
of (V(A),A) and of (V(B),B), where b_X counts vertices of X that also
touch the other side. This is the cyclomatic number of the
component-incidence graph.

*Proof sketch.* 3-connectivity and simplicity give b_X ≥ 3 for every
component that is not a single edge, so b_X − 2 ≥ b_X/3. Minimum
degree 3 puts every vertex in such a component. If the interior I_X
has at most N/2 vertices then N(I_X) lies in the boundary, so
b_X ≥ α|V(X)|/(1+α). If no interior exceeds N/2, summing gives
λ ≥ c·n. Otherwise expansion of the far side gives
b_X ≥ 2α|B|/(d(1+α)).

## Tree-sum lemma (~95%, DP-checked for n ≤ 1000)

For every full binary tree on n leaves

    Σ_{A≠root} min(|A|, n−|A|) ≥ n(log₂ n − log₂ 3).

Nodes larger than n/2 form a root path. A subtree of size s hanging
at reversed depth t contributes at least s log₂ s inside and s·t on
the spine. Jensen with Σ 2^(−t) ≤ 3 finishes.

## Consequences

**Theorem A.** For G as above every tree has
Σ λ(A) ≥ c·n(log₂ n − 1.585). So cost(M(G), ∅) = Θ(n log n), and
max_A λ = Ω(n) for every tree.

**Minor monotonicity (~90%).** cost(M,∅) ≥ cost(M',∅) for every
minor M', by restricting the tree and using that λ is
minor-monotone.

**Theorem C (~85%).** For every constant k there are cubic graphs on
N vertices and weight orders such that after exactly k Borůvka rounds
cost(M,P) ≥ c·(N/2^k)·log(N/2^k). Construction: replace each vertex
of a 3-connected cubic expander by a path on 2^k vertices with ruler
weights, so that round j merges level-j blocks and the contraction is
the expander itself.

Not proved: arbitrary bounded-degree expanders with adversarial
weights (the contraction may have parallel edges and 2-cuts; sketch
only, ~75%), and random weights (~70%).

**K_m is different.** The lemma gives only Ω(N log N) = o(n), and an
O(n) tree exists: a clique on s vertices is two cliques on s/2 plus
K_{s/2,s/2}, giving T(s) = 2T(s/2) + O(s²).

## What this does and does not say

* For a **fixed** transcript the tree measure loses a log factor:
  on bounded-degree expanders with P empty or k Borůvka rounds,
  cost = Θ(n log n), while a linear completion exists (KKT) and
  log₂ #answers = Θ(n).
* "Some O(n) preparation gives O(n) tree cost" is **equivalent** to
  "a linear algorithm exists": one direction is CHAIN_RANGE, the
  other is to run the algorithm, which gives cost zero. So the open
  question in CHAIN_RANGE is a restatement of the main problem.
* A certificate-only KKT step (each discarded edge above its F-path)
  leaves F ∪ L an antichain, hence is worth exactly the restriction
  to F ∪ L. KKT is linear because of geometric shrinkage across
  recursion levels, not because one level has small ranges.
* For general matroids Karger's lemma gives the same statement:
  after "solve the sample and filter" we hold cost(M|(F∪L), ∅) with
  at most r(1 + 1/p) labels. What graphs add is a linear filter and
  a rank-reducing step (Borůvka). A general matroid has neither.

## Numbers

Exact min-tree Σλ by subset DP, empty transcript: cubic N = 14
(n = 21) gives 61; K7 (n = 21) gives 66; 3×5 grid (n = 22) gives 57.
At n ≤ 22 expanders, cliques and grids are indistinguishable.

Heuristic upper bounds (recursive BFS bisection), Σλ/n: cubic 5.08,
6.18, 7.68, 8.36 at n = 96, 384, 1536, 3072, flat at 0.72·log₂ n;
grid 4.37 → 5.40, flattening.

## Not verified

No Lean. The robust lemma for contracted multigraphs is a sketch. The
expansion constant of the path-gadget graph was not computed. Whether
O(n) Komlós-style comparisons inside F make the tree cost O(N) is
undetermined; at n = 14, sorting F drops the cost from 30 to 14 and
from 19 to 0, but sorting F is not a legal linear preparation.
