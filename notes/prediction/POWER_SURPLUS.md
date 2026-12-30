# Price a contraction at nearly the current rank fraction

[Fractional bases and antichains](../projections/FACE_SURPLUS.md) give a sufficient condition using a small imperfect sample.

In the [surplus game](SURPLUS_GAME.md), contracting c independent
labels costs c projected losers. At rank fraction 2/3 we can lower
that price to arbitrarily close to c/2. The same argument gives a
reward for **splitting the remaining problem into pieces of different
rank fractions**, without identifying any winner or loser.

All statements concern the comparison model with free structural
work, strict orders and worst-input expected cost. Fix an integer
k ≥ 2. On a nonempty problem of rank fraction ρ ≥ 1/2 set

    θ = ρ − (ρᵏ − 2⁻ᵏ)/(k ρ^(k−1)).

Then 1/2 ≤ θ ≤ ρ and ρ−θ ≤ ρ/k. Use the actual ρ at each step.
We must fix k before varying the input size.

## A decision test

For every prior, make c adaptive comparisons. Choose a seed C and
certify a set D of losers in M/C. Delete D from that contraction.
Optionally give the remaining labels in ordered blocks, keeping their
internal orders. Require that concatenating them preserves the greedy
answer in the remaining problem. All certificates may be required to
hold for every linear extension of the comparison transcript. One
block is always legal. For each block use the minor contracting all
earlier blocks and restricting to this one. Write mᵢ for its size and
xᵢ for its rank fraction. Empty remainders contribute no blocks.

**Theorem.** Universal exact linear expected comparisons are equivalent
to the existence of a constant t > 0 such that every test admits

    E [ θ(|C|+|D|) − r(C) + ½ Σᵢ mᵢ(xᵢ−ρ)² − tc ] > 0.       (1)

We may simultaneously require the following promises, fixing an
integer b ≥ 8k, a real ε > 0 and any constant girth and cogirth cutoffs.

* 1/2 ≤ ρ ≤ 3/4 + k/b.
* r(X) > θ|X| for every nonempty proper X.
* r*(X) > (1/4 − k/b)|X| for every nonempty X.
* For true cheap prefixes P, E max_P |r(P)−ρ|P|| ≤ εn.
* Girth and cogirth exceed the cutoffs.

A solver takes C empty and D all losers, at least n/8. Fixing coins
of a universally correct tree with good prior cost suffices. In the
other direction **any positive expected margin** works. A strategy
may abstain or switch between the terms after seeing the comparisons.

For example at ρ = 2/3 and k = 16, θ is slightly above 5/8. Contract
100 independent labels and certify 60 projected losses. This makes
a strictly positive first term before comparison costs even with no
split. The half-rank price would leave a deficit of 40 losses.
At ρ = 1/2 the price stays unchanged, but the split reward remains.

## Why we can change the price

Write φ(x) = xᵏ − 2⁻ᵏ and Φ(M) = n φ(ρ), with Φ(empty) = 0.
For 0 ≤ x ≤ 1 and a = kρ^(k−1),

    φ(x) ≥ φ(ρ) + a(x−ρ) + (k−1)ρ^(k−2)(x−ρ)²
         ≥ a [x−θ + ½(x−ρ)²].                                (2)

For the first inequality expand the remainder after the linear term.
Dividing out (x−ρ)² gives a sum with nonnegative coefficients
starting with (k−1)ρ^(k−2). Equivalently induct on k by multiplying
the previous bound by x. Evaluating the tangent at 1/2 proves θ ≥ 1/2.
A single lost rank costs at most k potential units.

The children have total size n−|C|−|D| and total rank r(E)−r(C),
since deleting certified losers costs no rank. Sum (2) over them and
subtract nφ(ρ) = an(ρ−θ). The result is

    Σᵢ Φ(childᵢ) − Φ(M)
       ≥ a [θ(|C|+|D|) − r(C) + ½ Σᵢ mᵢ(xᵢ−ρ)²].

All child winners lift. Since a ≥ k/2^(k−1), the comparison price
in the potential argument can be chosen uniformly positive. It is
important that a is fixed before the experiment. Simply adding rank
fraction changes over a shrinking sequence could pay for a large
initial search with progress on a tiny remainder.

## Completing the reduction

Use the [surplus-game proof](SURPLUS_GAME.md#a-more-general-move)
with Φ in place of s and allow several disjoint proper children.
For clarity the score with winner reports I, total paid size Q and
ordinary comparison price u is

    b|I| + Σᵢ Φ(childᵢ) − Φ(M) − 64b² e − (b+1)Q − uc,

where e counts reports and child winners outside the current answer.
Reports and all children are disjoint. The test has I empty, e = Q = 0.
An unchanged single child is allowed as abstention. Stop a branch
when empty or strictly below half rank, leaving nonpositive potential.

Here are all the extra moves needed outside the promises.

* If a nonempty proper X violates the primal bound, contract it.
  By (2) this never decreases potential. This is a free strict shrink.
* For a bounded circuit delete its maximum, gaining at least aθ.
  For a bounded cocircuit report its minimum as a winner and contract
  it. Losing one rank costs at most k and reducing size at fixed rank
  increases Φ, so the net before comparisons is at least b−k.
  For a coloop in a free matroid the same bound follows directly.
* If U of size m has dual rank h ≤ (1/4−k/b)m, use the paid
  half-sample filter in the [surplus game](SURPLUS_GAME.md#cases-we-get-for-free).
  This includes excessive total rank by taking U = E. Report the
  returned winners and contract them. Their expected number is at
  least m−2h. Each earns at least b−k after contraction by (2)
  (or directly for an empty child). Thus
  (b−k)(m−2h) − (b+1)m/2 ≥ m/2. The filter costs O(m) ordinary
  comparisons in expectation.
* If the prefix bound fails, expose a grid by linear selection
  with mesh at most εn/2, sorting bounded cases. Because deviations
  change by at most one per label, the largest absolute grid deviation
  has expectation above εn/2. Split there. On deviation Δ the sum
  of squared deviations weighted by block sizes is at least Δ²/n,
  including the trivial zero case. Thus the expected gain is at
  least k 2^(1−k) ε² n/8 before O_ε(n) comparisons.

Take a sufficiently small common u. In the adaptive execution sum
potential over pending children. Each move replaces one term by the
sum of its children, so the potentials telescope exactly. A later
wrong report can be charged to a local error on its unique ancestral
path. No local error is charged twice since reports are disjoint.
Conditional laws are taken at the time of processing each child.
Uninformative abstentions can be pruned, and proper children shrink.
An initial nonempty problem oriented to at least half rank has
nonnegative potential. Free contractions alone cannot terminate it
below half or empty since they always leave a nonempty child.
Thus with q total reports and f wrong ones we again obtain

    E [ bq − 64b² f − (b+1)Q − uc ] > 0.

The [batch forcing, minimax and repair argument](SURPLUS_GAME.md#from-moves-to-an-exact-solver)
is unchanged. Only comparisons are bounded. Nothing here makes large
k inexpensive or permits k to grow with n.

## Implication for short lists

At a transcript with m targets admitting lists of length at most d
after contracting C, the [paid-tree construction](PAID_TREES.md)
produces an additional seed H and certified losses D with
|D|−|H|−p_d c' ≥ a_d m. Since θ ≥ 1/2, the net gain in (1) at
price at most θp_d is at least

    θ(|C| + a_d m) − r(C)

before the initial preparation bill. Thus on any losing prior at a
sufficiently low price, even at the empty transcript, **every**
contraction has at most (r(C)/θ−|C|)/a_d labels in circuits of
size ≤ d+1. This improves the old bound exactly where the rank
fraction is higher. We still lack a way to find enough witnesses or
rank variation on every prior.

[Lean](../../LinearMatroid/PowerSurplus.lean) proves (2)'s polynomial
remainder bound for all integer powers ≥ 2, tangent intercept bounds,
the child and projection calculations, binary branching accounting
and sampling margin. The strategy, prefix search and reduction to
the earlier game are written proofs.
