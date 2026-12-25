# Fractional Borůvka steps and the dense core

Status: hand proofs, short, not machine-checked and not tested
numerically. Confidence about 90% for Lemma 1 and Theorem 2, about 85%
for Lemma 3 and Corollary 4. This does not improve the general bound.
It gives a clean linear class containing graphic and cographic
matroids, and reduces the general question to matroids in which all
circuits and all cocircuits are large in a fractional sense.

## Model

The matroid is completely known and all structural computation is
free, including solving linear programmes with exponentially many
variables. Weights are distinct; only comparisons of two weights are
counted. Algorithms are Las Vegas; costs are expected numbers of
comparisons on every fixed order. G denotes the minimum basis.

## Fractional packings of cocircuits

For a matroid N on m labels with rank r, a **fractional packing of
cocircuits** is a weight y_D ≥ 0 on each cocircuit D with
Σ_{D ∋ e} y_D ≤ 1 for every label e. Let τ(N) be the largest total
weight Σ y_D. By linear programming duality τ(N) is also the least
total x(E) of a weight x ≥ 0 on labels with x(D) ≥ 1 for every
cocircuit D. Loops lie in no cocircuit. Write τ*(N) = τ(N*) for the
same quantity with circuits.

Examples. In a graph without isolated vertices every vertex star
contains a bond, and every edge is in at most two stars; weight ½ on
one bond inside each star gives τ ≥ v/2 > r/2 for v vertices. A
direct sum of k parallel pairs has τ = k. A uniform matroid U(r, m)
has τ = m/(m − r + 1) by symmetry, which is about 2 when balanced.
A matroid with a transitive automorphism group has τ = m/c*, c* its
cogirth.

**Lemma 1 (one round).** With at most m/2 expected comparisons one
can certify a set of winners of N of expected size at least τ(N)/4.
Dually, with at most m/2 expected comparisons one can certify a set
of losers of expected size at least τ*(N)/4. The certificates are
always correct.

*Proof.* Compute an optimal packing y. Every cocircuit is nonempty,
so y_D ≤ 1. Select each cocircuit independently with probability
y_D/2 and find the lightest label m_D of each selected D by a scan,
|D| − 1 comparisons. The expected cost is at most
Σ_D (y_D/2)|D| = ½ Σ_e Σ_{D ∋ e} y_D ≤ m/2. Each m_D is a winner: a
label that is lightest in a cocircuit is not spanned by the lighter
labels, which all lie in the complementary hyperplane.

Call a selected D *isolated* if no other selected cocircuit contains
m_D. The label m_D is fixed by the order, not by the coins, so
conditional on D being selected the expected number of other
selected cocircuits containing m_D is at most
Σ_{D′ ∋ m_D} y_{D′}/2 ≤ ½. Hence D is isolated with probability at
least ½ given that it is selected. Two isolated cocircuits have
different minima. The expected number of distinct certified winners
is therefore at least Σ_D (y_D/2)(½) = τ(N)/4. The dual statement is
the same argument in N* with the order reversed: the heaviest label
of a circuit is a loser. ∎

The integral case, linearly many disjoint circuits or cocircuits, is
the third bullet of "Further linear cases" in THEORY.md. The
fractional version needs no disjointness.

## A linear class

Fix 0 < δ ≤ 1. Call N **δ-rich** if τ(N) ≥ δm or τ*(N) ≥ δm, and
call it *balanced* if its rank and corank are both at least m/8.

**Theorem 2.** Suppose every balanced minor of M with at least one
label is δ-rich. Then the minimum basis of M is found in expected
O(n/δ) comparisons on every order.

*Proof.* Recursive procedure on a minor N with m labels.

* If the rank is below m/8: sample each label with probability ½,
  solve the restriction to the sample recursively, and discard the
  labels that are heaviest on a circuit with the sample optimum,
  by one randomised set-maxima call, expected O(m) comparisons
  (as cited in THEORY.md). By the sampling lemma the expected number
  of surviving labels is at most twice the rank, so at most m/4.
  Solve the survivors recursively. Expected total size of the two
  calls: at most m/2 + m/4 = 3m/4.
* If the corank is below m/8: the same in the dual with the order
  reversed.
* Otherwise N is balanced, hence δ-rich. Apply the round of Lemma 1
  on the rich side, contract the certified winners or delete the
  certified losers, and recurse on the remaining minor. Its expected
  size is at most (1 − δ/4)m, and the cost was at most m/2.

Every call is on a minor of M, so the hypothesis applies again. Each
node costs O(m) expected comparisons and the expected total size of
its children is at most (1 − δ/4)m. By induction on expectations the
total is O(n/δ). All discarded and contracted labels are certified,
so the answer is exact. ∎

Graphic and cographic matroids satisfy the hypothesis with δ about
1/16 on balanced minors (τ ≥ r/2 for a connected graphic matroid,
and components add). So do all classes closed under minors in which
balanced members have linearly many disjoint circuits or cocircuits.
Balanced uniform matroids, Reed–Muller matroids and random binary
matroids do not: their τ and τ* are O(1), about √n and O(1).

## What fails to be rich: the dense core

**Lemma 3.** Let K ≥ 1 and suppose τ(N) ≤ ηm/K. Then there is a set
S of at most ηm labels such that every cocircuit of N/S has more than
K labels. Dually, if τ*(N) ≤ ηm/K there is a set S′ of at most ηm
labels such that every circuit of N \ S′ has more than K labels.

*Proof.* Take an optimal cover x, so x(E) = τ(N) and x(D) ≥ 1 on
every cocircuit. Let S = {e : x_e ≥ 1/K}. Then |S| ≤ K τ(N) ≤ ηm.
The cocircuits of N/S are the cocircuits of N disjoint from S. On
such a cocircuit every label has x_e < 1/K, so it has more than K
labels. ∎

**Corollary 4 (reduction to the dense core).** Fix constants K and
η ≤ 1/16. Suppose there is a procedure which finds the minimum basis
in expected O(m) comparisons on every matroid N with m labels, rank
and corank at least m/16, and all cocircuits larger than K. Then
every matroid is solved in expected O(nK/η) comparisons. The same
holds with circuits in place of cocircuits, and it suffices to have
the procedure for those N that are minors of the input.

*Proof.* Run the recursion of Theorem 2 with δ = η/K. At a balanced
minor N that is not δ-rich, Lemma 3 gives S with |S| ≤ ηm and N/S of
cogirth above K. N/S has at most m labels, rank at least
m/8 − ηm ≥ m/16 and the corank of N, at least m/8, so the assumed
procedure solves it in expected O(m) comparisons. G(N/S) ⊆ G(N),
since contracting only adds spanners. Contract G(N/S) in N. What is
left has at most m labels and rank at most r(S) ≤ ηm ≤ m/16, so the
sampling step applies: a sample of expected size m/2 and survivors
of expected number at most 2ηm ≤ m/8. The node costs O(m) and its
children have expected total size at most 5m/8. Rich balanced nodes
and unbalanced nodes are as in Theorem 2. ∎

So the general question is equivalent, up to constants, to the same
question on balanced matroids in which **every cocircuit is larger
than a constant K of our choice**, or dually every circuit. In such
a matroid every fundamental graph has minimum degree at least K on
the winner side: each winner is exchangeable with at least K
outsiders at every basis. This is the degree condition under which
DENSE_SEAL describes connected dominating sets cheaply; with constant
K its level bill is O(m log K / K) in place of O(m).

## Caveat: the dense core is not an easier class

Codex's UNIFORM_WINDOW.md (free padding with 4r coextensions and 4r
extensions) embeds an arbitrary matroid on 2r labels into one on 10r
labels in which every set of at most 0.4N labels is independent and
every set of at least 0.6N spans, with the original problem surviving
under the order "coextensions first, old labels, extensions last".
So matroids with linear girth and cogirth are already as hard as all
matroids, and Corollary 4 can also be obtained trivially by padding.
What remains of this note is Lemma 1 and Theorem 2, the linear class,
and the remark that a failure of richness is witnessed by a small
contraction or deletion set inside the given matroid, without
padding. Codex also points out that a basic optimal packing has at
most m cocircuits, and one set-minima call on them certifies at least
τ winners on every order, not only τ/4 in expectation.

## What this does not do

With K of order H = 1 + log* n the dense side has level bills of
order m log H / H, and the sealing recursion then costs about
n H log H, while the rich side costs O(nK) = O(nH). That is the same
order as FLOOD and no better. A linear bound needs a method for
cogirth above a **constant** K, where the bills per level are a
constant fraction of m. The lemma only says that nothing else is
left.
