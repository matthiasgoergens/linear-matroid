# Random representatives with overlapping groups

Run [random nomination](NOMINATION_DEPTH.md). One obstacle to
using the tree argument is that a pivot outside a hidden group
can give it no useful split at all. We allow such losses, with
a bill paid by the original missing winners. We also allow large
rank-two minors. Only the branching **inside** a group matters.

## A deadline bound on the original instance

Use the [release notation and incidence bill](NOMINATION_TAIL.md).
Thus P ranges over hidden groups of rows of a reference basis,
with nonnegative weights w_P summing to one at each row.
Write k_P for the number of repeats in the singleton nominations
inside P, and e for the total deficit below unit coverage of
global winners by the weighted group answers. For a partition,
e counts winners missed by solving the groups separately.

Take an integer s ≥ 1. For each P choose a positive integer h_P.
One is always allowed. To justify a larger h, cover P by subsets
A with nonnegative weights c_A summing to **at least** one per
row of P. In every rank-two minor of the dual of the original
matroid, let the surviving nonloops from A occupy at most q_A
parallel classes, where q_A ≥ 2. Require

    16 h Σ_A c_A q_A^(h−1) ≤ s.                                  (1)

If the entire dual excludes U(2,q+2), one set P with q_P = q
suffices instead, by the extra excluded direction in the
[split proof](NOMINATION_DEPTH.md#fix-all-the-other-choices).
The condition only needs to hold for the specific minors used
in that proof, with the other pivots fixed in every reachable
state. No cover, minor bound or deadline needs to be supplied.

**Theorem.** After 1+5s rounds, the expected remaining rank is at most

    Σ_P w_P [(k_P − s h_P)₊ + 2^(−s) k_P]
      + [1 + (2 H + 3)s] e,                                     (2)

where H is the largest h_P used. In particular, for fixed q
and k_P ≤ c s log(2+s) for a sufficiently small positive c,
the bound is O_q(2^(−s) r + s log(2+s) e) on rank r. The same
conclusion holds when each P has a cover by O(s^α) sets of
bounded branching, for any fixed α < 1, with c adjusted accordingly.

Use the smaller of this estimate and the [deterministic
tail](NOMINATION_TAIL.md#A-bound-using-only-the-original-input).
The latter avoids the logarithm on the error term and is stronger
for small groups. The gain in (2) is that groups with many
repeats can now clear sooner even with some uncovered mass.

## Proof

Fix P and abbreviate h = h_P. In each round let p be its live
row count, v its number of different nominees, d its number of
chosen representatives and b = v−d. On every trajectory

    Σ_P w_P b_P ≤ e.

After the initial round the count is exactly k_P + b_initial.
Take 2s pairs of rounds, followed by s ordinary rounds.

For each pair starting at p > s, use primes for its second round.
We claim there is an indicator I of conditional probability at
most 1/16 given the past, such that

    d + d' + h b + b' + h I ≥ h.                                (3)

For v ≥ h take I = 0. This includes h = 1. Otherwise choose the
largest intersection S of the live group with one nomination
class C. Then |S| > s/h. Condition on every other pivot in the
first round. A pivot outside S in C pays b ≥ 1. For a pivot in S
use the first-difference tree on S. Its depth is a lower bound
on v'. Mark I precisely for a pivot in S of depth less than h.

Restrict the tree to S ∩ A, suppressing all unary nodes. Depths
can only decrease. Each remaining split has at most q_A children
by the rank-two test, including indicator splits with at most
two children. So at most q_A^(h−1) shallow leaves belong to A.
Weighting and summing bounds the total number of shallow leaves
by the sum in (1) without the factor 16h. The draw is uniform
in C, whose size is at least |S|. This proves (3) and the stated
conditional probability. For pairs starting at p ≤ s set I = 0
and require no progress.

Let X be the sum of the indicators. Each step multiplies the
conditional exponential moment by at most 1+3/16 ≤ 5/4, so

    Pr[X > s] ≤ (5/4)^(2s) / 4^s ≤ 2^(−s).

This uses no independence between groups or between steps.
Let m be the count at the end of the pairs, and put

    B = b_initial + Σ_pairs (h b + b') + Σ_final b.

If m ≤ s, the last s rounds leave at most their own total b,
since a live group loses at least 1−b rows. Otherwise all the
pairs started above s and summing (3) gives

    m ≤ k_P + b_initial + Σ_pairs (h b + b') − h(2s−X).

In either case the final count is at most

    (k_P − s h)₊ + B + k_P [X > s].

Take expectations and sum with the original weights. The initial
bill costs at most e, the pairs at most 2s(H+1)e and the last
rounds at most s e. This proves (2).

## From deadlines to exact optimisation

Take the two copies on the primal and reversed dual. For each
s let R(s) be the sum of the best two bounds, allowing a different
cover on each side at **each** deadline. Cap by n. The decisions
of the algorithm do not depend on any of these parameters. Running
until round 1+5T and finishing by the general solver costs expected

    O(n + Σ_{s<T, s a power of two} s R(s) + L R(T)),

for T a power of two and L = (1+log* n) log₂(2+2 log* n).
Indeed the pool is nonincreasing and equals the sum of live ranks.
Each round uses expected linear comparisons on that pool. Apply
the [general bound](../general/FUTURE_TREES.md) after freezing
the certified decisions. One can also run to completion.

For instance on both sides suppose the full branching bound q is
fixed and use fixed groupings. With T the first power of two ≥ L
the resulting estimate is

    O_q(n + Σ_P w_P min(L k_P, k_P²/log(2+k_P))
          + L² log(2+L) (e_primal + e_dual)).

Indeed h can grow as a constant times log(2+s), so the nonzero
positive parts for one group end at s = O_q(k_P/log(2+k_P)).
Sum the geometric scales and use Σ w_P k_P ≤ n across the two
sides for the exponentially small tails. This permits positive
uncovered mass without losing the logarithmic saving in the
group charge. It does not give linear comparisons on all inputs.

[Lean](../../LinearMatroid/NominationDeadline.lean) checks
accumulation over pairs, the deadline inequality and the two
exponential moment estimates. The tree capacity and incidence bill
are in the earlier files. The probabilistic and matroid arguments
linking them are mathematical proofs.
