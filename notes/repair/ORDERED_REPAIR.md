# Solve one order and sample the other

[Matrix repair](MATRIX_REPAIR.md) obtains coefficient 4 under the original block condition over any field and separates the two hypotheses even for binary matroids.

For the [small patch examples](SMALL_PATCH_COPIES.md) a good
maximising cut is easy to find once we can change the partition.
Take a basis whose complement spans, using the two spanning shores.
Make every label a singleton block. Put the basis first. This
is still optimal at the original block size bound. Both slices
are trivial. On reversing the order the restriction to the
complement is the only nontrivial problem, since contracting
the spanning complement leaves loops.

Here is a general algorithm suggested by this observation. A
single cheap ordered split is enough, with no maximality condition.
It gives a linear-comparison theorem with coefficient **4** in
place of [√24](JUMP_REPAIR.md) for a different structural measure.
The measure allows unrelated splits even between siblings.

## One step on any matroid

Fix a cheap-first order with public ties. Choose any partition
R,T of the current m labels of N. Write k = r(R)+r(T)−r(E).
Pay for the R-first order by solving

    N|R,    N/R.

Call the winners on R the set P and the losers on T the set Z.
All labels in R outside P lose globally, and all labels in T
outside Z win globally. Indeed the first local test removes
competitors and the second adds predecessors. We only need to
certify decisions inside the disjoint pools P and Z.

Now consider the opposite order. Its R winners are all in P,
and its T losers are all in Z, by the same monotonicity. So
the following filter tasks both have rank exactly k.

* On P use ((N/T)|P)* in reversed priority. Its rank is
  |P|−r(N/T) = r(R)−(r(E)−r(T)). Its losers win globally.
* On Z use ((N* / R)|Z)* in ordinary priority. Its rank is
  |Z|−(|T|−r(T)) = r(T)−(r(E)−r(R)). Its losers lose globally.

Here restricting to a pool containing the full optimum preserves
that optimum. Each dual reverses priority. Apply the
[sample filter](../sampling/SAMPLE_CUT.md) separately at rate p.
Solve only the samples recursively. Fix all certified decisions
and recurse on the residual. Use the original tasks for filtering
before applying any fixings. This yields an exact answer and

    expected total sample size ≤ pm,
    expected residual size ≤ 2k/p.

There is no extra charge for labels outside the pools. The filters
use expected O(m) comparisons. Up to orientation, the Z sample
is a minor of N|T and the P sample a minor of N/T. They therefore
form **one ordered pair**. In particular they spend at most one
copy of any future test cut by the [ordered inequality](DIAGONAL_REPAIR.md#2-keep-the-test-cut-fixed).

## A structural measure that adds across the sample calls

At scale b call an instance easy if all its components have at
most b labels. More generally allow any specified dual-closed menu
including these instances, solved at the same comparison rate.
Let q_b(N) be the minimum k over splits where the R-first order
has both slices easy. There is always a split since a basis first
gives only coloops and loops. Reversing the two shores under
duality proves invariance of q. A free structural search can make
this choice.

An ordered slice is a part of an ordered partition after contracting
all preceding parts and deleting later ones. Define

    J_b(M) = maximum sum of q_b(N_i)

over ordered partitions of M and arbitrary minors N_i of their
respective slices. In particular J_b dominates q_b. It is
monotone on minors, unchanged by duality and at most the smaller
of rank and corank. Indeed a basis first bounds q by both ranks,
and slice ranks and coranks each add. For monotonicity put the
outer contractions first and deletions last as extra parts, using
empty minors on those parts.

**Superadditivity across children.** For minors U of M|T and
V of M/T,

    J_b(U) + J_b(V) ≤ J_b(M).

Use monotonicity and concatenate maximising ordered partitions
of the two slices. This works for every future b, independently
of how T was chosen. Thus at depth j in the realised recursion
tree the sum of all J_b values is at most 2^j J_b(M). The residual
spends at most one copy and the sample children share one.
Equivalently group the calls by the j bits recording sample versus
residual, ignoring which of the two samples was taken.

A useful way to bound J_b is to give a single distribution of
root tests X and show that in every minor N there is a cheap
order with k ≤ C E λ_N(X traced to N). Then J_b ≤ C E λ_M(X)
by repeated ordered splitting on the same test. For instance if
every minor has such an order across some union of the traced
blocks of one fixed partition, fair unions give J_b ≤ 2K
where K is that partition's maximum cut, by the
[symmetric difference argument](DIAGONAL_REPAIR.md#2-keep-the-test-cut-fixed).
The empty split is allowed for an easy minor. Having a cheap
order only on M does not prove this hypothesis for all minors.

## Multiscale theorem

Let H(b) = 1 + log* b, using binary logs. If at every size
2 ≤ b ≤ n we have

    J_b(M) ≤ C n / [H(b) · 2^(4√log₂ H(b))],

then exact optimisation takes expected O_C(n) comparisons on
every input order. Use the [general solver](../general/FUTURE_TREES.md)
on the easy components. More generally take any nondecreasing H
starting at one with bounded successive ratios and easy solvers
costing expected O(m H(b) log₂(2H(b))) comparisons on m labels.

At depth j choose b_j, use a minimising order in each call and
let W_j be expected total size. Summing the conditional estimates
and using the pointwise J bound gives

    W_{j+1} ≤ p_j W_j + 2 · 2^j J_{b_j}(M)/p_j.

Set x_j = ceil((j+√j)²/4), A_j = 2^x_j, Δ_j = x_{j+1}−x_j,
p_j = A_j/(2A_{j+1}), and y_j = x_j+2Δ_j+j+3. Choose the largest
b_j ≤ n with H(b_j) ≤ max(1,A_j/(j+1)^6). At b_j=n solve
directly and stop. For all nonterminal j,

    J_{b_j}(M) ≤ B 2^(−y_j),     n ≤ B = O_C(n).

Indeed at large j the logarithm of the denominator in the
hypothesis is x_j + 2j + 2√j − O(log(j+1)), by bounded ratios.
Meanwhile 2Δ_j = j + 3√j/2 + O(1). Increase B for the finite
initial range. Both terms of the recurrence now use at most
half of B/A_{j+1} if W_j ≤ B/A_j. The expected costs
O(W_j H(b_j) log₂(2H(b_j))) sum to O_C(n), including termination.

The coefficient change comes from spending two copies per level
instead of three. We have not proved the new hypothesis from
the old K profile. The immediate open question is whether one
can bound J_b through inexpensive orders that may split the
original blocks, or replace the requirement of solving the first
order exactly. Half-rank uniforms alone require care with the
default menu. For n=2r and b<r a restriction to more than r
labels has a single large component, and contracting fewer than r
leaves one as well. Thus q_b=r there. Adding uniform selection
to the easy menu removes this example.

[Lean](../../LinearMatroid/OrderedRepair.lean) checks the pool
ranks given the endpoint counts, one-step size accounting, route
count and multilevel volume induction with denominators cleared.
Greedy containment, the structural measure and asymptotic schedule
are written proofs.

A [finite check](../../scripts/check_ordered_repair.py) uses full
orders as oracles on 100 random binary inputs. It tests both filter
orientations and exact residual recovery on all 3,670 ordered splits,
with 313,780 tests of the combined sample cut inequality.
