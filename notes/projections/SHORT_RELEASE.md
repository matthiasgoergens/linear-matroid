# One short explanation per winner can pay for a recursive sample

[Fractional explanations](FRACTIONAL_RELEASE.md) suffice in the same theorem and can reduce the total price from quadratic to linear.

How much of a sampled projection must we solve to certify enough
winners to pay for it? We can afford the entire sample at a small
**constant** rate under the following hypothesis.

Take a matroid presented as two disjoint bases of size q. Minimise
in strict order. Choose any basis B in expected O(q) comparisons.
For analysis only, choose X ⊆ B, contract B − X and keep all the
outsiders. Write N for this minor, F(X) for its minimum basis.
For each y in F(X) let P_y contain all labels of N cheaper than y.
Put

    d_y = min { |D| : D ⊆ X, y is spanned by P_y ∪ D in N }.

This number is positive. A winning row can use itself. The
[earlier price](PREFIX_ROWS.md) used the **largest** minimal
explanation. Here even one short explanation is useful.

**Sufficient condition for arbitrary matroids.** Suppose on every
two-base input we can choose B as above such that, for constants
δ > 0 and C < ∞, there is a hidden X satisfying

    E |X| ≥ δ q,      E Σ_{y in F(X)} d_y ≤ C q.                 (1)

Then exact optimisation takes expected O(n) comparisons for every
matroid on every order. X may depend on B, its random coins and
the whole order, but is fixed before the sample. Only B has to be
produced. We don't even need to recognise the rows in X, the
winners of N or their explanations. This is a recursive sufficient
condition. A promise at the root alone gives a profitable step,
not the whole linear algorithm.

In fact (1) can use a smaller price, of order d / log log d for
large d. We give the precise version below. Finding such a B in
general remains open.

## A single sample works inside a hidden contraction

For every T ⊆ B let F(T) be the free answer after contracting B − T.
It increases with T, by the greedy rank test. Independently release
each row with probability p, getting S. Compute

    H(S) = F(S) ∪ ⋃_{i in B} F(S+i).

These are all certified winners. Given F(S), this takes one batch
of cocircuit minima, as in [release overlap](RELEASE_OVERLAP.md).
Let W be the expected size of H(S) conditional on B and the order.

For any integer D ≥ 1 put L_D = #{y in F(X) : d_y > D}. Then

    p |X| ≤ p D W + L_D.                                        (2)

Indeed, the imaginary sample T = S ∩ X gives |T| winners drawn
from F(X). Take one such potential winner y with explanation A of
size d_y. If y wins in F(T), some i in A must have been released.
Otherwise all of A was contracted and the cheaper prefix spans y.
For each such i,

    Pr[i in S and y in F(T)]
      = p Pr[y in F(T+i)] ≤ p Pr[y in H(S)].

The equality forces the one coin on, and the inequality uses T+i ⊆ S+i.
Sum over i, then over y with d_y ≤ D. Count every other y at cost
one. This proves (2). The [self-nomination bound](RELEASE_CUBE.md)
used only target rows. Here even an outsider whose cheapest
explanation uses several rows contributes to the payoff.

## Why one rate isn't enough for the argument

Write d for a cutoff. The error term in (2) is divided by p. If we
only know (1), Markov gives Cq/d expensive winners. To make that
estimate small compared with pδq we would need pd large. But the
projection costs order pq log(1/p) in recursive volume. To pay
for it out of order q/d decisions we want pd log(1/p) small.

The same winners cannot saturate the Markov estimate at every scale.

## A distribution on rates

Assume 0 < δ ≤ 1 and take a power of two K ≥ 32/δ. For integers
j ≥ j₀ = log₂ K set

    D_j = 2^j,      p_j = 1/(K(j+1)D_j),      b_j = 1+⌊log₂(j+1)⌋.

Use the discounted price

    φ(d) = Σ_{j≥j₀ : D_j < d} D_j / b_j.

We need only E Σ_y φ(d_y) ≤ C' q. This follows from (1) with
C' = 2C by geometric summation. The last term gives the stated
asymptotic order, since consecutive terms double except when the
denominator increases, and even then their ratio is at least 4/3
once b_j ≥ 2.

Choose a fixed J large enough that

    A = Σ_{j=j₀}^J 1/((j+1)b_j) ≥ 4 K C'/δ.

The sum diverges by grouping j+1 between consecutive powers of two
and comparing to the harmonic series. Choose j with probability
proportional to D_j/((j+1)b_j), normalising by the sum Z of these
weights. Use **just that one rate**. Neither J nor Z depends on n.
The constants can be enormous.

By (2) at rate p_j,

    D_j W_j ≥ |X| − K(j+1)D_j L_{D_j}.

Divide by (j+1)b_j and sum. The expected number of distinct certified
winners in the random call is at least

    (A δ q − K C' q)/Z ≥ 3 A δ q/(4Z).                         (3)

This calculation also permits a different hidden X_j at each scale
if E|X_j| ≥ δq and E Σ_j D_j L_{D_j}(X_j)/b_j ≤ C' q.

## Paying the full bill

For the projection at rate p_j use t = ⌈log₂(1/p_j)⌉ nested
independent half samples of the remaining labels. Solve the
smallest restriction recursively. On returning from each level
apply the [sample filter](../sampling/SAMPLE_CUT.md) to its parent and call
the exact solver on the survivors. This is the accounting from
[release overlap](RELEASE_OVERLAP.md#paying-for-the-exact-projection).
Each solve has expected size at most 2p_j q. For the bottom this
uses 2^(-t) ≤ p_j. For each parent, conditional on that parent,
expected survivors are at most twice its rank, at most 2|S|.
The expected local comparison costs sum geometrically to O(q).

Thus expected recursive volume c_j satisfies

    D_j c_j ≤ 2(t+1)q/(K(j+1)) ≤ 6q/K ≤ δq/4,

since t ≤ 3j. After mixing, expected child size is at most
Aδq/(4Z), at most a third of (3).

Apply the [two-basis reduction](PARTIAL_STEP.md) repeatedly. At a
current size m we have m/4 ≤ q ≤ m. Every reported winner fixes
one original label in the chosen polarity. The expected sum of
current sizes in a pass is O(n) by (3), while the expected sum
of recursive sizes is at most n/3 by charging to decisions.
As usual generate the recursion first with mathematical answers,
then evaluate it in dependency order. The expected total size
is bounded by the geometric series, hence the tree is finite
almost surely. This proves the claimed comparison bound.

## Example separating shortest and longest explanations

Over the binary field take coordinate rows u₀,…,uₘ and v₁,…,vₘ.
For i = 1,…,m let xᵢ = u₀ + v₁ + … + vᵢ + uᵢ. A second basis
consists of the xᵢ together with copies of u₀ and the v's. Order
the xᵢ first in increasing i, then the original u₀ and v's, then
the rest. Take X = B equal to the coordinate basis.

All xᵢ win. Using xᵢ₋₁ for i > 1 gives an explanation on just
uᵢ₋₁, vᵢ, uᵢ. But the displayed expression on i+2 coordinates
is also inclusion-minimal modulo the prefix. Any nonzero combination
of earlier x's uses some uⱼ with 0 < j < i, absent from that
expression. Thus the shortest prices total O(m) while the longest
total Ω(m²) at this reference. The example separates parameters,
not the complexity of solving this particular input.

[Lean](../../LinearMatroid/ShortRelease.lean) checks the probability
amplification for an arbitrary event requiring a hit in a fixed
list, plus single-scale arithmetic. The explanation argument,
averaging over rates and recursive reduction are written proofs.
[Tests](../../scripts/check_short_release.py) check the individual and summed
inequalities for every X on small binary instances and verify
minimality in the example.
