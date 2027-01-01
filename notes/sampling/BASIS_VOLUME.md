# Pay only for the logarithm of the number of bases

Let b be the number of bases and d the largest distance |B − C|
between two bases. Put R(t) equal to the largest optimal expected
comparison rate per label through size t. The rate for minors of
the input suffices. Use a strict cheap-first order with public ties.

**Theorem.** If b > 1, exact optimisation takes expected

    O(n + (ln b) R(d))

comparisons on every order. The solver volume on minors of size
at most d is O(ln b) in expectation, with O(n) expected comparisons
outside the solver. At b = 1 return the unique basis for free.

This removes the rank term in [arrival volume](ARRIVAL_VOLUME.md).
Even when rank and corank are both large, ln b may be small.
For instance a long circuit in direct sum with a large parallel
class has d = 2 and only quadratically many bases. The bound is
linear whenever ln b = O(n / (H log(2H))) with H = 1 + log* d,
using [future trees](../general/FUTURE_TREES.md). It leaves the
exponentially many bases case open.

## Two restrictions followed by one small solve

Take any reference basis B and X = E − B. Solve

* M restricted to X, obtaining winners U,
* the dual restricted to B in reverse order, obtaining dual winners V.

This is the familiar restriction filter. All X outside U lose
globally, and all B outside V win globally. Fix those decisions by
deletion and contraction respectively. Solve the remaining minor
on U ∪ V. Fixing correct bits preserves greedy on the others.

Both ranks equal t = r(X) by the dual rank formula. In fact t
is the greatest distance from B, since any independent subset of X
extends to a basis. Hence t ≤ d. The residual size 2t costs only
O(t) outside comparisons and 2t solver labels by splitting at the
median and contracting the cheaper half for the second solve.
The two restriction solves use the arrival-volume bound. Dual
minor requests are simulated on primal minors by reversing the
order and complementing the answer.

## Accounting for the answers

Write b₁,b₂ for the numbers of bases of the restrictions. Then

    b₁ b₂ ≤ b,        2^t ≤ b.

Indeed the complement in B of a dual restriction basis is a basis
of M/X. It can be combined with any basis of the restriction to X,
giving distinct global bases. For the second inequality take a
basis I of X. Each subset J of I can be extended using only B to
give a basis meeting X in exactly J. Both inequalities are
independent of the realised weight order.

So the total expected solver volume is O(2t + ln b₁ + ln b₂) =
O(ln b). This proof charges every input to the small solver by
size and uses the rank-sensitive sampling algorithm only on the
two shores. It does not require a two-sided version of the
sampling lower bound.

## Why product forecasts can also see this scale

There is a single product forecast with log loss at most 2 log₂ b
on **every** basis. Choose the inclusion vector p in the base
polytope maximising the sum of binary entropies. Drop fixed bits.
All other coordinates are interior to (0,1), since mixing towards
uniform basis marginals would otherwise give an infinite positive
one-sided derivative. The first-order condition towards each basis
says its log loss is at most the sum of the marginal entropies.

To bound this sum, use the densest-first layers of
[arrival volume](ARRIVAL_VOLUME.md#why-a-count-of-bases-appears).
Their sizes and ranks mᵢ,dᵢ give nondecreasing densities aᵢ = dᵢ/mᵢ.
For every fractional basis the total mass on each initial sequence
of layers is at most its rank, with equality at the end.
For f(u) = u ln(1/u), the tangent inequality at the aᵢ therefore
gives

    Σₓ f(pₓ) ≤ Σᵢ mᵢ f(aᵢ) ≤ ln b.

Indeed the slopes are nonincreasing, so summation by parts makes
the linear correction nonpositive. The second inequality is the
ordered basis count within each layer. Apply the same bound to
1−p in the dual, and convert to bits. This connects the direct
argument to [confidence repair](../repair/CONFIDENCE_REPAIR.md),
which also handles forecasts chosen from a posterior. The direct
algorithm avoids computing any real-valued forecast.
