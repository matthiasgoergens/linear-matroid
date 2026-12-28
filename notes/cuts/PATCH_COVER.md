# Exact optimisation from overlapping local rank bounds

Fix a matroid M on n labels, minimise with public tie breaks, and
charge only weight comparisons. Here is one consequence. Pick **any**
reference basis and **any** layout of the labels. For each label x
let s(x) be the length of the shortest layout interval containing x
and all its neighbours in the fundamental exchange graph. Put

    H(s) = 1 + log* s,      L(s) = H(s) log₂²(2H(s)).

An exact minimum basis costs, in expectation on every fixed input,

    O(Σ_x L(s(x))).

A vertex pays once even if it has a million neighbours. More generally
we can use a different basis at each scale. The proof below also gives
a deterministic O(Σ_x log₂(2s(x))) bound by local sorting.

The point relative to [changing resolution](../trees/RESOLUTION.md) is to pay
the local rate itself, without a growing multiplier. We require bounds
on greedy decisions in **both** directions. A single quotient or a
prediction close in Hamming distance still needs a different argument.

## Two small solves on a set

A patch consists of a set A and two matroids Q,U on A. For every x
in A and every predecessor set S outside x, require the implications

    Q accepts x after S ∩ A   ⇒   M accepts x after S
                              ⇒   U accepts x after S ∩ A.

Acceptance means an increase in rank. The tight choices are Q obtained
by contracting the entire complement and U by deleting it, by diminishing
returns. Cheaper substitutes can further lower Q or raise U in this
order. Write g = r_U(A) − r_Q(A). For the tight choices g is the cut
connectivity λ(A). At rate c each of Q and U must have an exact solver
on every m-label minor costing at most cm expected comparisons, with
a common constant factor allowed.

Maintain the exact residual problem with certified winners C contracted,
certified losers deleted and V live. In both patch matroids contract
C ∩ A and keep only A ∩ V. **We need no solver for any other way of
handling the exterior of A.** Indeed apply the implications with S
equal to C together with all cheaper live labels. Thus all Q winners
win globally and all U losers lose globally. Fix them simultaneously.
Fixing subsets of the optimum and its complement preserves the remaining
optimum by basis extension and cancellation of the fixed weights.

The number remaining inside A is the difference of the two current
ranks. With d(T) = r_U(T) − r_Q(T) this is

    d((C ∪ V) ∩ A) − d(C ∩ A) ≤ g.

Indeed d is nondecreasing by applying the implications one label at
a time within A. This explains why we may come back to a patch after
solving other overlapping patches.

## The stopping rule and fractional bound

At stage j use any finite menu of patches of rate at most 2^j. While
some patch has s = |A ∩ V| > 2g, use it. At least half of the s labels
are settled. Hence the total sizes visited at this stage are at most
twice the number settled. Only the structural tests are repeated for
free. With randomised local solvers use fresh randomness conditional
on the current state.

For this menu put

    F_j = min  2 Σ_A w_A g_A + Σ_x max(0, 1 − Σ_{A containing x} w_A),

over nonnegative weights, counting each menu entry separately. On
stopping, at most F_j labels remain. Give each live label weight one.
Cover that unit by its incident weights and any shortfall. Interchanging
sums charges each patch at most 2g_A w_A. This works for **every**
choice of weights. The algorithm need never compute a fractional cover
or round it. Equivalently the live indicator is feasible in the dual
packing LP with capacities 2g_A and individual upper bounds one.

Start at j = 0 and finish at J with the whole matroid as an exact
patch of gap zero. The expected total is

    O(n + Σ_{0 ≤ j < J} 2^j F_j).                              (1)

Indeed stage j+1 starts with at most F_j labels. Deterministic local
bounds give the same deterministic conclusion. One can also use the
maximum **integer** packing instead of F_j. Even the original instance
may be replaced by any minor with the original bill, by starting with
its contractions and deletions already made.

For example, if at each rate there are exceptional sets X_j and Y_j
such that deletion of X_j and contraction of Y_j each admit that rate
hereditarily, use A = E − (X_j ∪ Y_j). Its tight endpoints are minors
of the respective cheap problems. Since λ(A) ≤ |E − A| we have
F_j ≤ 3(|X_j| + |Y_j|). Neither nesting nor agreement on exceptions
is required. Summable weighted exceptional counts suffice for linearity.

## A bill per vertex, even in dense graphs

Use a reference basis B. Join b in B to y outside B when replacing b
by y is legal. Write ∂A for labels **in A** having an outside neighbour.
Then

    λ(A) ≤ |∂A|.

Indeed B ∩ A spans every nonbasis label in A except possibly those
in ∂A, by fundamental circuits. And B outside A together with the
basis labels in ∂A spans the complement. Add the two rank bounds and
subtract |B|. No representation is required.

At each rate partition the layout into consecutive cells of width b,
clipping the ends. Use tight patches of weight one. By the last
inequality F_j is at most twice the number of vertices whose closed
neighbourhood meets multiple cells. We may minimise this count over
partitions, layouts and reference bases independently at each rate.

For the stated formula fix one layout and basis. Take b the largest
power of two with L(b) ≤ 2^j, capped at the next power of two above
or equal to n. The [general solver](../general/PORTAL_FLOOD.md) gives the
required hereditary rate. At the first rate covering n use a single
whole patch. For each earlier rate average over uniform shifts modulo
b, or choose a best shift by free structural search. The probability
of cutting the neighbourhood of x is at most min(1,(s(x)−1)/b).

For clarity, sum this probability times 2^j for one vertex of span s.
Rates with b < s sum to O(L(s)), since then 2^j < L(2b) ≤ L(2s).
For b ≥ s group by b. Rates in each group sum to at most 2L(2b).
Starting at the first power of two ≥ s and doubling i times gives
L(2b) ≤ O((i+3)^3 L(s)), since doubling increases H by at most one.
The probability is at most 2^(−i). Summing proves the claim by (1).
The same calculation works for the sorting rate log₂(2b).

For instance a hierarchy of cells of sizes b_j at rate 2^j with
at most n / (2^j (j+1)^2) boundary vertices in total per level costs
linear comparisons, even with arbitrary dense interactions inside
cells. The criterion gives no universal linear bound. For the
half-rank uniform matroid every reference graph is complete bipartite,
so small cells can have every vertex on the boundary. That example
is easy by a different choice of solver, namely selection on E.

[Lean](../../LinearMatroid/PatchCover.lean) checks the residual implications,
monotonicity of the rank gap, the bound on undecided occurrences,
fractional accounting with denominators cleared, and the visit bound
for a stage. The algorithm, solver composition, graph application and
asymptotic summation are written proofs.
