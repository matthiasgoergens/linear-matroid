# Nearby open problems in the literature

Literature check, 23 December 2026. These are problems for which I found
no general resolution. The confidence and evidence differ. In particular
the evidence on deterministic set maxima is older than the evidence on
basis exchange. Dates below distinguish the start of a problem from the
date of a more precise conjecture. The suggested experiments and
implications for this project are our own unless attributed.

Our own [bounded-degree preparation conjecture](notes/exchanges/SWAP_COMPONENTS.md#bounded-degree-preparation-conjecture)
is a reformulation of the main optimisation question, separate from
the literature problems below.

| Problem | Vintage | Connection |
| --- | --- | --- |
| [Deterministic set maxima](#set-maxima) | 1980 problem | Exact exchange partners for binary matroids |
| [Gabow's serial exchanges](#gabow) | 1976 | Our reduction to two prescribed bases |
| [Cyclic orderability](#cyclic) | 1988 | A structural ordering of the balanced instances |
| [Rota's basis conjecture](#rota) | 1989 | Simultaneous rearrangement of many bases |
| [Sparse paving prevalence](#sparse-paving) | 1970 antecedent, 2011 formulation | Worst weights on a typical matroid |
| [Deterministic median constant](#median) | 1970s problem, 1990s–2000s bounds | Uniform matroids and the cost of asking for an ordered boundary |
| [Unavoidable minors at large girth](#girth) | 2025 | A direct conditional linear algorithm |
| [Grace–van Zwam 4.2](notes/structure/HYPOTHESIS.md) | 2018 | Highly connected members of proper minor-closed classes |

## Set maxima

[Forecasting the remaining gaps](notes/general/GAP_FORECAST.md) gives a
written deterministic O(n log₂(2+log₂(n+1))) comparison bound for
n sets on n keys. The linear deterministic question remains open here.

Given n distinct ordered keys and n known nonempty subsets, can we find
all n maxima with **O(n) deterministic worst-case comparisons**? All pairs
of keys may be compared. Only the order is unknown. The balanced case
suffices for O(n+m) on m subsets by splitting into batches or padding.
It need not settle the sharper dependence on m when m is much larger.

[Pettie and Ramachandran, §§1 and 6](https://web.eecs.umich.edu/~pettie/papers/random-mst.pdf)
trace the problem to [Graham, Yao and Yao (1980)](https://mathweb.ucsd.edu/~ronspubs/80_01_shortest_distance.pdf).
[Goddard, Kenyon, King and Schulman (1993)](https://doi.org/10.1137/0222020)
give optimal randomised bounds, in particular linear expected comparisons
here. [Banerjee's 2018 problem statement](https://math.gmu.edu/~geir/CAGSabstracts/Spring18/Indranil-Banerjee-spr18.pdf)
explicitly describes the deterministic gap. I found no subsequent general
deterministic solution. Recheck this status before claiming novelty.

**Exact equivalence to an exchange task.** Take a binary representation
[I | A] where column j of A indicates subset j. Give the identity columns
the unknown keys and make all other elements heavier in a known order.
The identity basis is already known to be minimum. For each outside
element, the best basis element to remove on forcing it in is exactly the
maximum in that subset. In the other direction take the fundamental
circuits of any given basis. Thus the task of naming every best removal
has the full set-maxima difficulty even for binary matroids. A yes/no
optimality test or the output of one optimum basis carries less information.
A deterministic solution would remove the randomisation from the filtering
step in [our sampling argument](THEORY.md), leaving the choice of sample.

## Gabow

Given a partition into two bases A and B of rank r, can we swap them
in exactly r symmetric exchanges, using every item once? At each step
the two updated sets must both be bases. Equivalently order A followed by
B around a circle so every r consecutive elements are a basis.

See [Gabow's 1976 conjecture as Conjecture 1.14 in Matroids are Equitable](https://doi.org/10.1007/s00493-026-00217-y)
and [Bai and Zhang, December 2026, p. 2](https://arxiv.org/pdf/2612.05473#page=2),
which still lists the general problem as open. Known cases include regular,
split and strongly base-orderable matroids. The [two-bases reduction](THEORY.md)
makes this an especially natural target. The conjecture alone supplies
no comparison algorithm.

**A concrete binary test.** Write the prescribed pair as [I | A] with
A invertible. After swapping identity columns indexed by S for columns
indexed by T, both sides are bases exactly when A[S,T] and A[Sᶜ,Tᶜ]
are nonsingular. This follows by eliminating the surviving identity
columns on each side. Look for a path of feasible pairs from (∅,∅) to
([r],[r]), adding one row and one column at each step. A failed search
can be certified by the set of reachable states and the missing terminal
state. This tests a prescribed pair, not connectivity of the entire
exchange graph. See [the exhaustive checks and Lean scope](gabow/README.md).

## Cyclic

The Kajitani–Ueno–Miyano conjecture asks whether a rank-r matroid on
n elements, r > 0, admits a cyclic ordering with every r-window a basis
exactly when

    r |X| ≤ n r(X)   for every X ⊆ E.

Necessity follows by summing window intersections with X. For sufficiency
see [Bérczi et al., Conjectures 1–3](https://arxiv.org/pdf/2411.01061#page=2),
[van den Heuvel and Thomassé on coprime parameters](https://arxiv.org/abs/0912.2929)
and [McGuinness on paving matroids](https://arxiv.org/abs/2308.12239).
A [2026 rank-three argument and Lean development](https://github.com/afletcher22/Rank3KUM)
address a special case. I have not audited that code.

For n = 2r the condition is precisely partitionability into two bases
by matroid partition. Gabow additionally requires the *specified* parts
as intervals. The coprime theorem leaves the half-rank case untouched
for r > 1. Also, a cyclic order is chosen without weights. It need not
make its intervals cheap to solve. In fact the two complementary r-windows
are both bases and hence have maximum possible connectivity λ = r.
This shows why [our low-separation method](notes/structure/MINORS.md) cannot just split
there.

## Rota

Given r disjoint labelled bases of a rank-r matroid, can their r²
occurrences be arranged in r rows, one basis per row, so that all r
columns are bases too? Each column must use one item from each row.

[Montgomery and Sauermann](https://arxiv.org/abs/2508.05601) date the
conjecture to 1989 and obtain (1−o(1))r disjoint transversal bases and a
cover by (1+o(1))r transversal bases. The [December 2026 saturation
preprint](https://arxiv.org/abs/2612.11180) studies variants allowing
multiplicities. The exact single-copy problem for arbitrary matroids
remains the target. It is relevant to organising overlapping local
computations, though a partition into independent sets alone gives no
local rejections.

## Sparse paving

Does the fraction of labelled n-element matroids that are sparse paving
tend to one? Both the matroid and its dual must be paving. Separate the
1970 motivation in Crapo and Rota from the precise Mayhew–Newman–Welsh–
Whittle formulation in 2011. [The 2026 paper on non-sparse paving
matroids](https://arxiv.org/pdf/2605.11054) gives that history and
examines a possible route to disproof. The [logarithmic counting
result](https://arxiv.org/abs/1411.0935) does not establish a ratio of one.

A positive answer implies deterministic linear comparisons for almost
all labelled matroids, uniformly over the weight order on each, by the
[first r−1 elements argument](THEORY.md). This is a different quantifier
from random weights on a fixed matroid. A weaker sufficient target for deterministic linear comparisons
would be that almost all matroids have both girth ≥ r−O(n/log n) and
cogirth ≥ n−r−O(n/log n). Select the safe light and heavy tails in
linear comparisons and sort the O(n/log n) undecided elements. By
duality of the uniform distribution on labelled matroids, proving the
one girth estimate with high probability would give both via a union
bound. This weaker target is a project question.

## Median

How small can the leading constant be for exact median selection by
deterministic worst-case comparisons? The classic lower and upper
benchmarks I found are [Dor and Zwick's lower bound](https://doi.org/10.1137/S0895480199353895)
of (2+ε)n for a fixed ε > 0 and [their upper bound](https://doi.org/10.1137/S0097539795288611)
below 2.95n. The exact constant is the question, rather than the
already settled linear order of growth.

For odd n the lower half including the median is the minimum basis of
the corresponding uniform matroid. A leaf identifying the median must
fix which elements precede it, since its earliest and latest possible
positions coincide. The reverse conversion may cost another scan of the
selected basis for its maximum. Do not automatically transfer leading
constants between the two outputs.

## Girth

[Davies, Hatzel, Knauer, McCarty and Ueckerdt, Conjecture 6](https://arxiv.org/pdf/2504.21797#page=5)
ask whether, for each fixed t, every cosimple matroid of sufficiently
large girth must contain at least one of

    U(2,t+2), U(t,t+2), M(K_t), M(K_t)*

as a minor. Their Theorem 1 proves the finite-field version with only the
two clique alternatives for each fixed finite field. Their Conjecture 8
replaces the long line in this list with the bicircular matroid of K_t.
The general questions are newer than the basis-ordering conjectures.

**Conditional algorithm.** Fix t and exclude the four minors of
Conjecture 6. Every nonempty minor either has a cocircuit of size one or
two, or is cosimple and has a circuit of size bounded solely in terms of
t. In the former case contract the lightest cocircuit element. In the
latter delete the heaviest circuit element. Each step costs O_t(1)
comparisons and removes one element. This gives deterministic linear
comparisons in the stated free-preprocessing model. The same proof
already works unconditionally over any fixed finite field excluding
both clique minors. A counterexample to this short-circuit/short-cocircuit
algorithm would need care about cosimplicity and the excluded minors.

## Status traps

* [Larson's counterexample](https://arxiv.org/abs/2607.02208) disproves
  the general symmetric-exchange connectivity assertion even for a pair
  of bases. It separates two different decompositions. Gabow asks for a
  path from one ordered pair to its own reversal. These are distinct
  quantifiers. [Recent positive results for subclasses](https://arxiv.org/abs/2612.02473)
  do not restore the general assertion.
* [A November 2026 preprint](https://arxiv.org/abs/2611.08869) reports
  an optimal strong matroid secretary guarantee. It does not guarantee
  finding the exact offline optimum in linear comparisons.
* The [1/3–2/3 poset conjecture](https://www.stevenheilman.org/~heilman/papers/one_third_two_third.pdf)
  has a recent claimed proof. It is omitted from the open list. Even a
  balanced split of linear extensions need not split the possible optimum
  bases in comparable proportions.
