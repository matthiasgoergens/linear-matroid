# Scale the number of copies of an arbitrary matroid

[Counting capacity increases](PILOT_BREADTH.md) gives expected linear comparisons for the union of k copies of any matroid when k ≥ L^(1+η) for any fixed η > 0, with L = ⌈(1+log* n) log₂(2+2 log* n)⌉.

[Linear comparisons through sparse submodular tables](ROUTE_TIMES.md)
gives exact expected linear comparisons for O(n) bounded-arity,
bounded-width tables with unrestricted variable degrees. This includes
unions of arbitrary bounded-size matroids with O(n) total incidences.

[Routing through submodular tables](LOCAL_TRANSPORT.md) extends the
sparse network bound to hidden variables and arbitrary local matroids.
Bounded-size union operands with O(n) incidences suffice, and slow
incidence growth gives linear comparisons.

[Padding repeated unions](UNION_OBSTRUCTION.md) cannot produce Vámos
even by minors when every multiplicity is at least three. Arbitrarily
high multiplicities give exactly the minors of transversal matroids.

Let N be **any** matroid on n labels. We want the cheapest maximum-size
set that can be coloured with d colours, each colour independent in N.
For example N may be graphic and we want as many edges as possible
that can be split among d forests, minimising their total cost.
We never need a comparison algorithm for N as a subroutine.

Write H = 1 + log* n, B = ⌈H log₂²(2H)⌉ and P = B ⌈log₂(2B)⌉. If the
answer has size r, an exact Las Vegas algorithm takes expected

    O(n + P r / √d)

weight comparisons on every fixed order. In particular d ≥ P² gives
linear comparisons **uniformly over N**. All structural work is free,
including finding a colouring once the labels are known. Use public
tie breaking. The result also applies to the dual by reversing the
order and complementing. This is a written proof, with Lean coverage
specified below.

The starting point was [sampling shared prices](BLOCK_PILOT.md).
There can now be arbitrarily many shared constraints. Instead of
estimating a separate price on each, we exploit the freedom to
recolour a sampled set.

## The mixed theorem

Take matroids N_j on the same labels, allowing loops, and positive
multiplicities d_j. Let M_d be the union of d_j copies of each N_j.
Write G for its greedy answer. Fix any partition of G into sets
I_{jc} independent in N_j, c = 1,…,d_j. Put r_j = Σ_c |I_{jc}|.
The comparison bound becomes

    O(n + P Σ_j r_j / √d_j).                                  (1)

It holds for every such assignment, so one may minimise the charge
in hindsight. No assignment is given to the algorithm. Taking
rank-one N_j supported on arbitrary eligibility sets recovers the
repeated-job problem.

Here is the sampling result behind (1). Include labels independently
with probability p. For any integers 0 ≤ k_j ≤ d_j, let A be greedy
on the sample S in M_k. For X_j binomial with parameters d_j,p,

    E |(G ∩ S) − A| ≤ Σ_j (r_j/d_j) E (X_j − k_j)₊,
    E |A − G|       ≤ Σ_j (r_j/d_j) E (k_j − X_j)₊.            (2)

The coefficients are sharp. In a single rank-one uniform operand
with at least d labels, the losses are exactly (X−k)₊. As the
number of labels grows, for fixed d,k and p > 0, the extra winners
converge in expectation to E(k−X)₊ since the sample fills k seats.

## 1. Delay the winners

Let g(T) = Σ_j d_j r_{N_j}(T). For each cheaper-first prefix X
take the greatest minimiser T ⊆ X in the matroid union formula

    r_{M_d}(X) = min_{T ⊆ X} g(T) + |X − T|.

The minimisers are nested. Indeed minimise the same submodular
function g(T)−|T| on each growing domain. Intersection and union
of minimisers on nested domains minimise on the smaller and larger
domain respectively. Thus greatest minimisers exist and increase.

Since |G ∩ X| = r_{M_d}(X), equality holds throughout

    |G ∩ X| ≤ |X − T| + Σ_{jc} |I_{jc} ∩ T| ≤ |X − T| + g(T).

Consequently every loser in X already belongs to T, and every
colour I_{jc} fills the N_j rank of T. The same conclusions hold
for every chosen optimal colouring.

Write T₀ = ∅, T₁,…,T_s for the distinct sets in the chain. In layer
T_i − T_{i−1} put its winners first and then its losers. Finish with
the tail E − T_s, entirely winners. This new order can be obtained
by delaying winners past losers and permuting winners among themselves.
In fact a loser enters the chain exactly on arrival. A winner cannot
enter before arriving. In a layer formed at a loser the winner comes
first, so no winner passes an earlier loser to the left.

On every fixed sample this change can only **decrease** the number of
G labels selected by M_k. For an adjacent swap across a loser this
is diminishing returns on the winner. Later prefixes are unchanged.
Swapping two winners preserves their total contribution. Thus losses
and extra winners in the delayed order upper bound the original ones.
All changes to the order are for analysis.

## 2. A submodular lower bound on retained winners

Write R for rank in M_k. For the winners W_i in layer i put

    f_i(S) = R(T_{i−1} ∪ (W_i ∩ S)) − R(T_{i−1}).

Use the same definition on the tail with previous set T_s. These are
submodular functions of S. Each lower bounds the selected winner
count in its layer in the delayed scan. We contracted **all** earlier
labels, whereas the scan has seen only their sampled part.

For each j and any choice of k_j of its colours, their union across
all j is M_k-independent. Inside every T_i it fills

    C_i = Σ_j k_j r_{N_j}(T_i)

places. This is also an upper bound on R(T_i) by the union formula.
Thus R(T_i) = C_i, and those chosen colours in T_i span T_i.
Consequently f_i(S) is at least the number of sampled winners of
the chosen colours in that layer. Indeed their earlier chosen
colleagues form a basis of the contracted set, and adjoining these
winners preserves independence. This works in the tail too.

## 3. Correlate the coins in the proof only

For any submodular function f we can lower bound E f(S) by replacing
the independent coins within each I_{jc} by one common coin of bias
p, independently across colours. Fix everything outside one colour.
List its labels in any order. On a subset, the marginal of each
present label is at least its marginal after **all** previous labels.
Taking expectations gives at least (1−p) times the empty value plus
p times the full value. Apply one colour at a time. The selected
winner count itself need not be submodular. This is why we first
constructed the functions f_i.

Under the common coins retain up to k_j active colours uniformly
within each type and pad with inactive colours to k_j if needed.
Each colour has probability E min(X_j,k_j)/d_j of being both active
and retained. By Section 2, summing the f_i over any collection of
layers with a_j winners of type j gives an expected lower bound

    Σ_j (a_j/d_j) E min(X_j,k_j).

Over all layers subtract this from Σ_j p r_j to bound losses.
Over the layers through T_s subtract it from C_s to bound gains,
since all losers are there. In this second application
a_j = d_j r_{N_j}(T_s) ≤ r_j. This proves both parts of (2), even
when the full optimum leaves many colour classes below rank.

## 4. Use the samples

Apply the [multiscale algorithm](SCALED_PILOT.md#an-exact-algorithm-using-several-sample-sizes)
with M_k at sample rate p = 2^(−i), k_j = floor(p d_j). These
matroids are fixed independently of all sample coins. For μ = p d_j
at least one, E|X_j−k_j| ≤ √μ + 1 by variance. Below one the
expectation equals μ. Hence the expected sample error is at most

    2 √p Σ_j r_j / √d_j.

At each ascent the fundamental circuit filter predicts each label's
status when restored alone. Its own coin does not affect this bit,
so the expected parent error relative to the restricted original
answer is twice the child sample error. Add the parent's own sample
error and use exact mask repair. The sum of √p is bounded and
the expected total sample size is O(n), proving (1).

## Why this does not immediately give the general bound

One might try to recover an arbitrary N by reserving d−1 whole
bases in the union. Extend N by d−1 parallel copies of each member
of a fixed basis, form the d-fold union of the enlarged matroid,
then contract the added labels. The resulting minor can be strictly
freer than N, precisely because recolouring is possible.

For example take the binary columns a=(1,0), b=(0,1) and
x=y=(1,1). Use basis a,b. For d ≥ 2 put d−2 pairs of added a,b
copies in separate colours. Place the last added a with x and the
last added b with y in the two remaining colours. Thus x,y are
independent after contraction but parallel in N. Even a reduction
that preserved the matroid would need to handle the increase in
ground size. With d = 1 the estimates hold but give no improvement
over the general solver.

## Checks

[UnionPilot.lean](../../LinearMatroid/UnionPilot.lean) verifies the common
coin inequality with arbitrary integer weights for keep and skip,
the adjacent delay inequality and the loss and gain arithmetic.
The chain, matroid union and algorithmic arguments are written proofs.
Run `python3 -B scripts/check_union_pilot.py` for an independent subset-rank
check of both directions of (2) on 513 small binary inputs, including
loops and repeated columns, at three sampling rates and every
0 ≤ k ≤ d ≤ 8 with d positive.
A further 600 instances use two different operands and minimise the
two bounds independently over all splits of G between the types.
