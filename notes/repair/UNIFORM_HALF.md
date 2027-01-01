# One rounding for every order

[Short projected paths](CHAIN_PROJECTION.md) replace the height of each hidden chain by the number of visible steps.

[Recombining quota columns](REGROUP_CAPS.md) solves the high-rank counterexample below with error at most one per key by constructing new rows.

For the [halving question](HALF_COUNTS.md) it is enough to toss fresh
coins on each instance. When can we choose the rounding once, even
before the surrounding problem or comparisons are specified?

Consider a sum f of normalised monotone integer submodular terms fᵢ
on d coordinates, with positive ranks rᵢ = fᵢ(full). The coordinates
can occur in any number of terms. Write

    R = Σ rᵢ,    B = Σ rᵢ²,    r = max rᵢ.

There is a single subcollection with sum g satisfying

    max over orders π of ‖Δπ f − 2Δπ g‖₁
        ≤ O(√(d B log(2r))).                                    (1)

A uniformly random subcollection has this bound in expectation
**with the maximum inside**. Unweighted enumeration can find a
deterministic minimiser. For repeated coefficients one may pair off
identical terms and apply (1) only to leftovers. For bounded ranks
the bound is O(√(dR)), independent of arity. In particular this gives
simultaneous halving for coverage by arbitrary hyperedges, each
contributing one when hit.

The bound survives adding arbitrary common submodular costs to f
and 2g and then minimising over hidden variables. Indeed split the
chain variation of f−2g into positive and negative parts as in
[projected variation](../adaptive-tests/PROJECTED_VARIATION.md#1-a-contraction-theorem).
The difference of the two variations on every complete chain is
the same endpoint difference. Hence their maxima sum to exactly the
left side of (1), and neither maximum increases under projection.
The proof works also for a joint domain closed under union and
intersection, by restricting the variation potential to feasible
sets. The feasible visible sets must still include all requested
prefixes. To get an integer half of the projected problem, use
even common costs, or charge their rounding separately. For a
modular vector one can round to even at cost at most d.

## Counting distinguishable restrictions

For every order π and every vector z of d signs form the vector

    wᵢ = ⟨z, Δπ fᵢ⟩ / rᵢ  in [−1,1].

Give index i probability rᵢ²/B. We first bound the size of a set
of such vectors separated in the resulting weighted Euclidean norm.

On any list of l indices the number of possible restrictions is
at most

    2^d binom(d+lr,d) ≤ [2e(1+lr/d)]^d.                        (2)

Fix the signs. The **sum** of greedy vectors for these indices
determines the whole tuple. One proof uses the uniqueness of the
minimum of the linear functional with coefficients given by the
true key positions on each base polytope. Indeed each greedy vector
maximises all prefix sums and any different vector loses on at least
one prefix. A tuple with the same total has the same objective and
hence agrees in every component. Equivalently use
[count decoding](COUNT_REPAIR.md#from-counts-to-answers) on symmetric
copies. The nonnegative integer totals sum to at most lr. This
proves (2), even with repeated indices.

Let M ≥ 2 vectors be pairwise separated by more than ε, 0 < ε ≤ 1.
Every two differ on probability at least ε²/4, since each entry
differs by at most two. Draw l = ⌈12 ln M / ε²⌉ independent indices.
The union bound over pairs gives a list separating them all. By (2),

    ln M ≤ O(d log(2r/ε)).                                      (3)

In detail, with y = (ln M)/d one has l ≤ 14 ln M / ε², so
y ≤ ln(2e(1+14r y/ε²)). Bound the right side by
ln(30e r/ε²) + ln(1+y) and use ln(1+y) ≤ 1 + y/2.

## Sum over resolutions

Let σᵢ be independent fair signs and define

    X(w) = Σ σᵢ rᵢ wᵢ.

The left side of (1) for the corresponding subcollection is the
maximum of X. For any list of L differences w−w' of norm at most
ρ, the expected maximum absolute difference of X is at most

    ρ √(2B ln(2L)).

Indeed each exponential moment at t is bounded by
exp(t² B ρ²/2) by multiplying cosh bounds. Sum over both signs
and all L candidates, take the log, divide by t and optimise.

For j ≥ 0 take a maximal 2^(−j)-separated set. Approximate each
w by a member within 2^(−j) and start at the zero vector before
level zero. At level zero the difference has norm at most one.
At later levels the consecutive approximations differ by at most
3·2^(−j). Each list of possible consecutive pairs has log size
O(d(log(2r)+j)) by (3). The family is finite, so sufficiently
fine approximations are exact. Telescope and sum the expected
maxima, using

    Σ_{j≥0} 2^(−j) √(log(2r)+j) = O(√log(2r)).

This proves (1). A direct union bound over all orders would have
charged log d even at rank one.

## A fixed subcollection can fail at high rank

For ordinary matroid terms, a fresh sample on any one order has
expected absolute error at most √(dR), by summing per-coordinate
variances. In contrast **no fixed choice** need attain even o(R)
simultaneously when R is quadratic in d.

Use the [cap family](../batches/HEAVY_KEY.md#a-bit-for-each-of-exponentially-many-sets)
on d = 16k leaves. It supplies exponentially many 8k-sets with
pairwise intersections at most 6k. Choose t = Θ(d) small enough
to index distinct sets A_U by all subsets U of the t rows, plus
one spare. In row i take the rank-8k matroid imposing quota 7k
on every A_U with i outside U. Leave the spare uncapped.
The intersection bound gives augmentation as in the linked proof.
When A_U comes first, its last k leaves all win in rows of U
and all lose elsewhere.

For any fixed choice, write σᵢ = +1 on omitted rows and −1 on
retained rows. Let U be a largest sign class. On the displayed
order the last k test coordinates each have absolute error |U|.
The total error is at least kt/2 = R/16. The choice may even be
an arbitrary integer linear combination of the original rows,
since the residual multipliers 1−2cᵢ are nonzero odd integers.
This distinguishes uniform from inputwise sampling. It does not
rule out a different integer submodular helper.

## A sharp example at rank one

Take the N² edge terms of complete bipartite coverage. For any
fixed signs choose a random subset of leaves by fair coins, then
put the centres, then the remaining leaves. The discrepancy at
each centre is the sum of signs of its incident remaining edges.
After centring this is a fair sign sum of variance N/4. By symmetry
and the [fourth-moment estimate](../lower-bounds/AGGREGATE_GRID.md#pay-for-variation-or-for-error)
the expected magnitude is Ω(√N). Thus some order gives Ω(N^(3/2)),
matching (1). This is sharp for choosing terms, while the
[aggregate lower bound](../lower-bounds/AGGREGATE_GRID.md) applies
to arbitrary integral submodular helpers.

The counting and probabilistic arguments here are written proofs.
