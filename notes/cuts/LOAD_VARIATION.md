# Cut load is half the variation of prefix connectivity

Use a reference basis B on E and the [two cross-only lists](CUT_LOAD.md).
Write s(S) for their combined length at the cut S. For each actual
cheap prefix P, including both endpoints, form the minor

    N(P) = (M / (B ∩ P)) | (B △ P).

It has basis B − P. Measure the connectivity of S in N(P), ignoring
absent labels, and call this integer a(P). Then

    2 s(S) = Σ_{successive P,P′} |a(P′) − a(P)|.

In particular every prefix gives a lower bound s(S) ≥ a(P). The
variation can be much larger than the peak. Take disjoint parallel
pairs, one row and one outsider each, put all rows on the same
side, and list the pairs consecutively with each outsider first.
The path returns to zero after every pair and peaks at one.

## Proof

Let X = E − B. For row set R and outsider set C write k(R,C) for
the number of winning outsiders after contracting B − R and deleting
X − C. Thus k is also the number of losing free rows. By complementing
the dual solution, s(S) is the sum of the two primal counts

    k(B − S, X ∩ S) + k(B ∩ S, X − S).

For the first direction let

    f(S,P) = r((B ∩ P) ∪ (S ∩ (B △ P))) − |B ∩ P| − |S ∩ (B − P)|.

The rank argument is equally (B ∩ S) ∪ (P ∩ (B △ S)). Hence this
quantity counts winning outsiders minus losing rows so far in the
first cross-only scan. It starts and ends at zero. Adding the other
direction gives precisely a(P) by the rank formula in the minor.
Each label is free in just one scan. Thus every winning outsider
adds one, each losing row subtracts one, and all other steps are
flat. This proves the identity.

If B fills a prefix P to rank, the path is zero there. More generally
at any collection of such boundaries the load is the **sum of the
loads on the interval minors** with local references restricted from
B. Indeed in a scan, the earlier reference rows, whether free or
contracted, span everything earlier. The later contracted rows are
independent modulo the entire current and earlier intervals because
their union is spanned by its rows. They do not change any internal
test. This also proves equality of the individual decisions.

## A lower bound valid for every tree

Call a label robust at scale d if the following test succeeds.

* For b in B, the cheaper labels still span b after removal of
  **any** at most d of them.
* For x outside B, use the same test in the reversed dual.

The tests are against the actual order. Let Z count robust labels.
For every rooted full binary hierarchy, with s(U) paid at each
subtree U, and every h ≥ 1 with 2^h ≤ d,

    2 Σ_U s(U) ≥ h Z.                                         (1)

First every set A of at most d labels has s(A) at least its number
of robust labels. In the scan with internal rows against external
outsiders, a robust row still loses. Its predecessors contain all
cheaper labels except possibly the internal outsiders. Apply the
dual argument to count robust outsiders too.

Next, for any connected component formed by cutting tree edges, let
A be its original leaf set. Then

    s(A) ≤ Σ_{boundary edges e} s(U_e),

where U_e is either side of e. Indeed the exterior leaf sets beyond
those edges partition E − A. Each winning external outsider survives
deleting the other exterior groups. It also survives releasing the
other groups' contracted rows, since its predecessor set only shrinks.
This charges it to the corresponding edge. Repeat in the dual.

Finally remove edges whose child depth has a specified residue
modulo h. Every component has fewer than h levels of internal edges,
hence at most 2^h original leaves. Summing the two bounds charges Z
to at most twice the removed load. Sum over all h residues. Each
edge is removed once, proving (1). This works even for a comb.

The same proof allows **an arbitrary set of marked labels** if
every A with at most 2^h total labels has s(A) at least the number
of marks in A. Robustness is just one way to supply marks.

[Lean](../../LinearMatroid/LoadVariation.lean) proves the directional rank
identity, signed scan step, total variation formula given endpoint
closure, and the last sum over residues. The interpretation as
connectivity, tree partition and robustness argument are written
proofs. [Finite checks](../../scripts/check_prefix_load.py) verify every prefix
and every aligned interval on small binary and Vámos inputs.

See [the pivot obstruction](../structure/PIVOT_LOAD.md) for a use on expanding
binary matroids with arbitrary references.
