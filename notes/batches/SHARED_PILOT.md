# Pay for a common set of demands once

[Deletion spans](DELETION_SPAN.md) handle many pilots exactly when
their conditional closures have small joint height on each block.

[Local samples](LOCAL_ANCHOR.md) let each block omit a few expensive
rows. They still ask that the retained part of each block be cheap
in isolation. Here a single pilot can pay the common cost of all
blocks. **The pilot itself may contain expensive rows, and we need
not know which ones.**

The key is a short list of supersets. Even when a pilot has a
million rows and we should omit three, we can use a list whose
length depends only on three and the accuracy. Approximation goes
in a useful direction. Every local marginal cost can only decrease.

## The guarantee

Use the comparison cells, groups and cost f of the local theorem.
Write X(U) for the true cells demanded by groups U and g(U) = f(X(U)).
Use nonnegative group benefits, counted once per group. The score
of W is its benefit minus g(W). Structural work is free.

Specify a pilot J, omission allowance d ≥ 0, accuracy 0 < ε ≤ 1
and public blocks B with parameters a_B,t_B as before. Set r = g(J)
and T = Σ_B a_B² t_B. A benchmark takes

* A ⊆ J missing at most d groups of J,
* any union of pieces U ⊆ B with fewer than a_B omissions and
  **g(A ∪ U) − g(A) < t_B**.

Write W for the union including A. Blocks may overlap one another
and J. One may skip any block.

**Theorem.** On every run we can return a solution of score at least
score(W) − εr simultaneously against all such benchmarks, with a
spanning report for the returned solution. For fixed d,ε the expected
comparison cost on every input is

    O_{d,ε}(n log₂(2 + (r+T)/n)).

In particular r,T = O(n) suffice. The pilot may itself be chosen
from earlier comparisons, using fresh coins from that point on.

## Build the list with two cell spans

Use the local algorithm on just J with d+1 colours and no truncation.
Its analysis uses the actual rank r as a bound on each active value.
The expected comparison bill is O(n log₂(2 + (d+1)² r/n)).
We now have a spanning report for **every** P ⊆ J with at most
d omissions. Keep J alone if d = 0 or r = 0. Otherwise set

    h = floor(εr/d).

Start at P = J, adding every visited P to the list. At depth d stop.
At other nodes, take its report and assign each reported cell to any
one of its owners in P. Sweep the groups in any order, giving each
the increase in f when its assigned cells are added. Recurse on P
minus i for each group i with load greater than h. This search is
entirely unweighted once the reports have been found.

The loads are nonnegative and sum to g(P) ≤ r, so there are fewer
than or equal to d/ε children at each node. The list length M is
at most Σ_{j=0}^d floor(d/ε)^j, interpreting the first term as one.

**Why some P works for each A.** At a node containing A, the total
load assigned to groups in A is at most g(A). Indeed remove all
other groups from the sweep. The surviving increments only grow
by diminishing returns, and their reported cells lie in X(A).
If g(P) > g(A)+dh, the at most d exceptional groups therefore have
total load greater than dh. At least one is a child choice. Follow
that child, still containing A. After at most d removals we obtain

    A ⊆ P,      g(P) ≤ g(A)+dh ≤ g(A)+εr.

This argument uses the loads of the actual report. It needs no
knowledge of the hidden target A or of all true cells of P. A test
using only the loss on removing each single group could fail when
two exceptional groups have identical demands.

## Two more spans for all the local searches

For each listed P let Y be its report and use

    f_P(D) = f(Y ∪ D) − f(Y)

as the cost for every local block. This is normalised, monotone
and integer submodular. The report has the same effect as X(P)
in every extension. Thus the cost test on U is precisely
g(P ∪ U) − g(P) < t_B. Batch all these local searches by summing
the first span functions, then the second ones, as in the local
theorem. Conditional on the list the expected bill is
O(n log₂(2 + MT/n)). Keep the best scored union including its
pilot P, also allowing the empty fallback. Adjoin Y to the local
reports to get a spanning report in f.

For the listed P found above, every benchmark piece still passes
by diminishing returns. The same inequality applied to the union
of pieces V gives

    g(P ∪ V) − g(A ∪ V) ≤ g(P) − g(A) ≤ εr.

All benchmark benefits survive, proving the claim. In particular
the approximation loss is paid once across the entire solution.

## Random pilots and shorter lists

If a public random choice of J admits a benchmark of margin γn
with probability at least δ, and r ≤ Cn, taking ε < γ/(2C)
and using the empty fallback gives expected score at least δγn/2.
One can for instance choose a uniform block if a constant fraction
can each pay for the common part. No test of pilot quality is needed.

If d grows and only a fixed benchmark matters, sample one path by
choosing the next deletion proportionally to load, stopping at depth
d or zero total load. Until a suitable P is reached the exceptional
groups carry more than εr whenever the excess exceeds εr. Thus the
success probability is at least ε^d. For failure probability η run
ceil(ε^(−d) ln(1/η)) paths, retaining all prefixes, and batch as
above. For r,T = O(n) this gives expected comparison cost

    O(n (1 + log(1+d) + d log(1/ε) + log(1+ln(1/η)))).

This version can miss the target score. The reported score is always
correct. The target must be fixed before the paths are drawn.

## Binary example with a shared cost across every block

Fix k ≥ 2. Make b blocks of l+1 coordinate rows, with b even, l
large. Each has one z and l ordinary x rows. Put N = bl. Choose
positive even c proportional to N with c ≤ N/(10k), and take l
large enough that b ≤ c. Number all ordinary rows from 1 to N.
Let u be the sum of all ordinary rows, Z the sum of all z rows.
Over GF(2) use the following outsiders.

* c dense vectors u+xⱼ for j ≤ c,
* N−c vectors xᵢ+Z for c < i ≤ N,
* a copy of every z.

Eliminate Z by the copies. The first c coordinates of the dense
vectors form I+J with J all ones, invertible because c is even.
Thus the two sides are disjoint bases. Guess the coordinates with
empty transcript and use fundamental eligibility. Order the dense
vectors first, then ordinary rows, then the xᵢ+Z vectors, then
z rows and finally their copies. Use a public binary row tree in
which every block has at least two ordinary rows on each side of
the root. The blocks need not be subtrees.

Keeping any z as a demand row forces all N−c middle outsiders,
costing at least k(N−c), more than all row benefits. On the other
hand every ordinary row hits at least c−1 dense outsiders. Its
individual cost is already at least k(c−1). Thus local caps of
order l alone fail for growing b, and every fixed number of global
random colours contains a z in each colour with high probability.

Take **any** block as the pilot, omitting its z. The remaining
pilot hits every dense outsider on both sides of the root. Buying
all c roots costs kc+b+c including the b rows z and c missing
coordinates forgiven as holes. This is optimal even for just the
pilot. With no root purchase each outsider needs at least two
slots, costing 2kc ≥ kc+b+c. With any dense root purchase all z
holes are forgiven, and each dense outsider either pays for its
own missing coordinate or needs an extra slot. This gives the
same lower bound. The purchases cover every other ordinary row
for free.

So d = 1, a_B = 2 and **t_B = 1** suffice throughout. The benchmark
score is N−kc−b−c, linear even at k = 96. In this example the pilot
with z included is too expensive, so the omission matters. As in
[the cover decoder](ROW_ANCHOR.md#recovering-actual-purchases) the
largest optimal right set gives a certified prediction after dropping
forgiven rows. This is a comparison of sufficient conditions on a
specific preparation.

## Checks and limit

[Lean](../../LinearMatroid/SharedPilot.lean) checks the load budget, the
exceptional charge, existence of a heavy exceptional child and both
extension inequalities. The list construction, probability and
comparison accounting are written proofs. [The checker](../../scripts/check_shared_pilot.py)
tests 225,984 extensions of pilot choices with overlapping owners
and binary ranks. The remaining issue is to find suitable pilots
and local pieces on general two-basis inputs. A common cost might
itself require many blocks to expose.
