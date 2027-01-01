# Why correcting a single rounded rank can cost a constant fraction

[Adding two banks and truncating](../repair/EXTREME_EXTENSION.md#a-concrete-separation) preserves the separation even on extreme rays.

Can we [halve a grouped rank](../repair/HALF_COUNTS.md) by fixing
only the squares where division by two breaks submodularity?

On a Boolean square write a for the bottom value, b,c for the sides
and d for the top. If a+d ≤ b+c, flooring all four halves fails
exactly when **the square is tight, both sides odd and both ends
even**. Indeed the original slack is nonnegative, rounding can lose
at most two units before division, and the resulting numerator is
even. One can shift the parity by an arbitrary modular function first.

A natural repair adds an integer submodular J with positive slack on
each offending square. For example pay one rank-one quota on {i,j}
for every pair of directions ever offending. This works because that
quota gives slack one at every square in those directions. With no
initial shift, the total absolute error on every order is at most
m plus twice the number of paid pairs, by telescoping the quota
increments. One can share a quota across pairs, for example a uniform
rank t fixes every defect with bottom size t−1 at total cost 2t.

Here is a limit even on optimally shared corrections. We allow
arbitrary signed submodular functions before and after rounding.
The obstruction concerns the *shape* of the error, regardless of the
price charged for the correction.

## Statement

Use the complete bipartite graph with N = 4n leaves and d = 2r−1
centres, one parallel pair per edge, one copy at each endpoint.
The grouped rank F counts edges touched. There are m = N+d keys
and v = 2Nd labels. For any integer submodular g let E = 2g−F.
Write E_y(S) for its marginal at centre y.

Suppose that for each centre y, adding any set of leaves U to a
background S disjoint from U and y satisfies

    E_y(S ∪ U) − E_y(S) ≤ 2B.                                  (1)

In particular this holds if E differs from any real submodular H
by a function of oscillation at most B. Each marginal changes by
at most B from that of H. Hence B = 1 covers

    g = floor((F + P)/2) + J

for arbitrary integer submodular P,J, taking H = P + 2J. Modular
shifts and a global choice of ceiling are included. Even arbitrary
set-dependent choices of floor or ceiling work with B = 2.
We require g itself to be submodular throughout.

**Theorem.** Fix any ordering of the centres. Choose j uniformly
from 0 through d, take the first j centres, then a uniform permutation
of all leaves, then the remaining centres. For 1 ≤ k ≤ n put
L = 2n−k+1. The expected total absolute marginal error D satisfies

    D ≥ (r L / 2) (1 − 4B/k) / (1 + 4r(k−1)/n).                (2)

In particular as d tends to infinity with d = o(N) and
B = o(N/d), the error is at least **(1/16 − o(1)) v**.
Choose k growing faster than B but slower than n/r.
The same prior works for every random mixture chosen before the
order. Only the leaf errors are charged.

In contrast [uniform halving](../repair/UNIFORM_HALF.md) gives
O(√(mv)) = o(v) error simultaneously on all orders by selecting
edge terms. Thus every sufficiently accurate halving must allow
large *increases* of some centre error marginal. The prior itself
is easy for comparisons, since the centres have known order and
all leaves lie in the same gap. This is a separation of numerical
representations, not a comparison lower bound.

## The block argument

Fix j < d. Use the first j centres and i leaves as background S,
the next centre y and the next k leaves T. At fixed centre set,
F is modular on leaves, so E is submodular within the leaf side.
For x in T write

    c_x = E_x(S+y) − E_x(S),
    l_x = E_x(S+y) − E_x(S+y ∪ (T−x)) ≥ 0.

Each c_x is odd because the edge xy contributes exactly one unit
of slack to F. Take U to consist of **all** x with positive c_x.
Along a walk adding U in any order, the change in E_y when adding
x after W ⊆ U−x is

    E_x(S+y ∪ W) − E_x(S ∪ W) ≥ c_x − l_x.

Here we used diminishing returns twice, once on each leaf slice.
Summing and using (1) gives Σ max(c_x,0) ≤ 2B + Σ l_x.
Since c+1 ≤ 2 max(c,0) for odd integers,

    Σ c_x + k ≤ 4B + 2 Σ l_x.                                  (3)

The sign-selected walk is only a proof device. The input distribution
never needs to know g. This strengthens the random-subset argument
in [aggregate rounding](AGGREGATE_GRID.md) when (1) is available.

## Averaging

Let u(i,j) and a(i,j) be the mean and mean absolute E marginal of
the next leaf after i leaves and j centres. Put A_j = Σ_i a(i,j)
over i = 0,…,N−1. By holding out a uniform leaf and permuting the
others, u decreases weakly in i. Throughout n ≤ i ≤ 3n we have
|u(i,j)| ≤ A_j/n, since either sign persists for at least n entries
in one direction.

Average u(i,j) over i = n,…,3n−k to obtain w_j. By exchangeability
the expected loss l_x for a uniform x in T at fixed i,j equals

    u(i,j+1) − u(i+k−1,j+1).

Summing over i leaves only k−1 terms at each end, hence the average
is at most 2(k−1)A_{j+1}/(nL). Divide (3) by k and average to get

    w_{j+1} − w_j ≤ −1 + 4B/k + 4(k−1)A_{j+1}/(nL).

Sum over r consecutive transitions starting at each j = 0,…,r−1.
Each loss term occurs at most r times. The endpoints pair the two
halves of the index range exactly once, and L |w_j| ≤ A_j. Thus

    r² L (1−4B/k) ≤ (1 + 4r(k−1)/n) Σ_j A_j.

The middle run alone contributes Σ_j A_j/(2r) to D, proving (2).

The reverse of (1), bounding decreases instead, gives the same
result. Walk the negative c_x, upper bound each change by c_x
plus the loss on the slice **before** adding y, and use
1−c ≤ 2 max(−c,0). The loss now involves A_j and the drift
reverses. Thus closeness to a supermodular perturbation also fails.

[Lean](../../LinearMatroid/ParityDrift.lean) checks the square
criterion, absorption of J and the arithmetic of (3) for a list of
steps given their walk bounds. The matroid construction, derivation
of those bounds and averaging are written proofs.
