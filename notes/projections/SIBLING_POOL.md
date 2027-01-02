# Share the next training sample across siblings

[A binary obstruction](MOVING_BAND.md) explains why larger local searches alone cannot lower the order of the smoothing estimate. [Shared selections](QUOTA_FORECAST.md) bypass it on the example.

Let B be any reference basis of an n-label matroid, n ≥ 1, in a
fixed strict cheap-first order. Contract B − T and write F(T) for
the free greedy winners, including any winning released rows. Put

    U_h = ⋃_{|T|≤h} F(T),     G = F(B),     H = 1 + log* n,
    λ = (3+√5)/2 = 2.61803…

**Theorem.** For any integer h ≥ 1 one can report W with
U_h ⊆ W ⊆ G using expected

    O(n λ^h log₂(2H))

weight comparisons on every order. The constant is absolute.
This improves the [separate pool schedule](POOL_RELEASE.md)
with base 3. At h = floor(log₃ H) the new cost is
O(n H^0.877 log₂(2H)), below the general exact upper bound.
For h ≤ 2 use the [linear pair search](TABLE_ROUTE.md).

This is a search for certified winners. On a uniform matroid with
a reference disjoint from the optimum, U_h contains just the first
h winners when h is at most the rank. Another step such as selection
is required in that example. We do not know a general strategy
guaranteeing enough reports for linear optimisation.

## Why a child need not train from scratch

Imagine a parent with a red child, a green child and many others.
The red child releases every red row. Before going deeper it needs
two training answers obtained by releasing some extra rows. Choose
the **same extra rows** in every child. We can forecast the training
answers with the parent's method, adding to its pool the singleton
nominees of those extra rows. Each colour keeps its own guaranteed
nominees. Once the forecasts are corrected, the colour's nominees
are already settled and need no space in the next pool.

The following argument controls both the errors in those forecasts
and the number of distinct keys in all the next pools. It is
important to pay for the union even when a key has many occurrences.

## One parent, including the next preparations

Use local notation F after contracting all the free winners already
found on this path. The remaining frozen rows form a basis. Further
releases give precisely the additional winners by
[release lifting](PAIR_ENERGY.md#getting-the-reports). Let q be the
number of remaining rows. Use the [smoothing lemma](SMOOTH_RELEASE.md)
with t ≥ 4, m ≥ 16t and

    p = 2/m,     b = tp.

Draw the pilot A and larger training mask K ⊇ A by that lemma
(K is called Z+D+E there). We have already computed F(A), F(K).
The training pool needed at this parent is just C = F(K) − F(A).
For i outside A find the unique member of F(A+i) − F(A) by
one batch of cocircuit minima. Write L(V) for the union of these
nominees for rows in V − A. Thus |L(V)| ≤ |V|.

Colour the rows uniformly and independently with m colours.
For each colour T we need F(A ∪ T) and the two answers

    F(A ∪ T ∪ A'),     F(A ∪ T ∪ K'),

where A' ⊆ K' are the **next** level's training masks shared
across siblings. Use empty masks at the last split. Generate a
common padding mask D containing K', with independent row coins
of rate 1/(m−1), independently of the present training and colouring.
We justify this coupling below. For each colour, T ∪ D is exactly
a product sample of rate p, since

    1/m + (1−1/m)/(m−1) = 2/m.

Define the missed set of this larger test by

    E_T = F(A ∪ T ∪ D) − (F(A) ∪ C ∪ L(T) ∪ L(D)).

By smoothing and linearity of expectation,

    E Σ_T |E_T| ≤ 10m q p²/b = 20q/t.                         (1)

Use the *same* additional pool of keys P = C ∪ L(D) in every child.
For each of the three targets, contract the known winners
F(A) ∪ L(T) in the target minor, then restrict to the remaining
available keys of P and solve there. Restore the known winners.
By the [pool forecast lemma](POOL_RELEASE.md#what-to-do-at-one-parent)
the missing winners are exactly those outside the known winners
and P. They belong to E_T by monotonicity. The forecast has no
more labels than the true answer, so costs at most 2|E_T| bit
errors. Correct all three families in one count repair. We need
never compute E_T.

The new pool for child T is

    C'_T = F(A ∪ T ∪ K') − F(A ∪ T ∪ A').

The subtracted answer includes F(A) ∪ L(T). Therefore

    C'_T ⊆ C ∪ L(D) ∪ E_T,
    |⋃_T C'_T| ≤ |C| + |D| + Σ_T |E_T|.                       (2)

The first term can even be shared across different parents when
taking the union over a whole level. Charging the entire next
sample separately for every child would lose this saving.

## Coupling without conditioning on a forecast

Use an independent random experiment at each depth, on the
**original** rows B. All nodes at that depth use the same pilot,
training mask and colouring restricted to their remaining rows.
An earlier path's actual row set depends only on earlier pilots
and colours. We keep all branches, including ones with empty
releases. Its local matroid is determined by those releases and
the fixed input order. Consequently the unconditioned experiment
at this node, given that path's earlier pilots and colours, has
the required product laws.

At depth j let N_j bound the number of parents, with N₀ = 1,
and use m₋₁ = z for an integer z ≥ 4. Take

    t_j = z N_j,      m_j = 16 t_j m_{j−1},     N_{j+1} = N_j m_j.

Thus b_j = 1/(8 m_{j−1}). The next training mask K' has independent
bits given its grid index, of common rate s ≤ 6b_{j+1} = 3/(4m_j).
Indeed the pilot plus the compensating draw has rate at most
4b_{j+1}, and the two guards each have rate b_{j+1}. Extend K'
to D by adding each absent row independently with probability

    (1/(m_j−1) − s)/(1−s).

This is in [0,1] and gives exactly the desired product law even
conditional on the next grid index. D depends on the next training,
but is independent of the present experiment. At the last level
use s = 0. In (1) we do **not** condition on earlier padding,
computed answers or comparison transcripts. Those could disclose
future coins. The solves are exact, and all comparison subroutines
have pointwise cost guarantees with fresh private randomness.

## Comparison bill

It suffices to treat λ^h ≤ H. Otherwise use the
[general solver](../general/FUTURE_TREES.md) to return G. Choose
z = (2H)^8. At the root
compute the two answers with [sparse count repair](../repair/ROOT_REPAIR.md)
using empty forecasts. The expected total rank is at most n/z,
so this costs O(n) expected comparisons.

Write R_j for the expected number of distinct keys in all pools
C at depth j. Then R₀ ≤ n/z. At every level the expected sum of
padding sizes over all parents is at most N_j n/(m_j−1) ≤ n/z.
Equation (1) costs at most 20n/z across the level. Hence by (2)

    R_j ≤ (1+21j)n/z.

* All singleton nominations cost expected O(n log₂(2+N_j))
  comparisons by [shared extrema](../../THEORY.md#verification-and-sampling).
* The three restricted solves per child together use expected
  at most (2+21j)n/z distinct keys and at most 3N_{j+1} occurrences
  per key. Apply [dense count repair](../repair/HYBRID_PASSES.md)
  with zero forecasts on that union, skipping an empty union.
  This costs O((1+j)n H log₂²(2H+3N_{j+1})/z) in expectation.
* Correct the full targets with sparse count repair at expected
  cost O(n + H log₂²(2H) · 120n/z) = O(n). The total absolute
  error after summing predictions by key is at most the total
  bit error. Counts determine the separate answers by uniqueness
  of the minimum on every component.

For the population bound put l = log₂(16z). The pair
(log₂ N_j + l, log₂ m_{j−1}) evolves by

    (u,v) ↦ (2u+v,u+v).

Starting from (l,log₂ z) it is bounded by the process starting
from (2l,l). This latter process is one step beyond (l,0),
whose pair after j steps is l times (Fib(2j+1),Fib(2j)).
Thus log₂ N_j = O(λ^j log₂(2H)). In particular the dense bill
is O(n) at every split, since λ^h ≤ H and j ≤ h.

Run h−2 splits for h ≥ 3. At the frontier use the
[tall pair table](TALL_TABLE.md) on all remaining bases. It costs
expected O(n log₂(2+N_{h−2})). Follow the colour of any remaining
row of a fixed witness at each split. The pilot may release even
more rows. At most two witness rows remain at the frontier. Lifting
and monotonicity prove coverage, and every report is a genuine
winner. Summing the geometric bounds proves the theorem.

## Checks

[Lean](../../LinearMatroid/SiblingPool.lean) verifies the containment
behind (2), the union charge, the Fibonacci recurrence and rate
arithmetic. [The earlier Lean proof](../../LinearMatroid/PoolRelease.lean)
bounds each restricted forecast. The coupling, assembly of the
probability bounds and overall algorithm are written proofs.

[Small checks](../../scripts/check_sibling_pool.py) use direct
greedy scans on 2,053 rank-three families, with a seeded basis,
order and training extension. They test 704,179 forecasts, including
121,725 with a nonempty padded gap, and check the padding probabilities
on a separate rational grid. They do not measure the batched solver.
