# Charging a cycle across different price cutoffs

Two comparisons can give information even when neither pair ever
competes for a place in the basis. The comparisons need not even
have overlapping price ranges in the auxiliary order. Here is an
unconditional rank bound for arbitrary matroids extending the
[window sweep](WINDOW_SWEEP.md). It uses the [cycle argument](../trees/FIBRE_REPLAY.md)
with one important change. Which pairs can be charged together
now depends on the cutoff, but **one real order must work at every
cutoff**.

[Pricing whole bases](BASIS_PRICE.md) removes the additive coupling
error and gives a test for mixtures with hidden components.

## A four-label example

Take two independent parallel pairs (a,b) and (c,d), selecting
one label per pair. The only real comparisons known are

    b before c,    d before a.

Give the labels auxiliary costs 0,1,2,3 respectively. The auxiliary
optimum takes a,c. Every real completion must take b or d or both,
since otherwise a,b,c,d,a would form a strict cycle. So at least
one unit of auxiliary cost is lost. At each cutoff separately the
minimum rank deficit is zero. In particular d,a,b,c preserves the
first pair and b,c,d,a preserves the second.

With independent uniform auxiliary costs in [0,1] the exact expected
loss against the best compatible basis is 1/20. The cycle matters
when a and c both win, with probability 1/4. Given that event,
the smaller of the two gaps has tail (1−t)⁴ on [0,1], hence mean
1/5. Both **direct** partner probabilities of the queried pairs
are zero. Repeat on disjoint copies for a linear separation.

## A cutoff test from rank alone

Fix arbitrary costs S and a cutoff t. Write L for the low labels
with S below t. Form a bipartite graph D on low x and high y by

    r(L+y) = r(L),      r((L−x)+y) > r(L−x).

Thus y is spanned by L and x is necessary. For a real order Q let
G(Q) denote its greedy minimum basis. Take any induced matching J
in D. Then

    #{(x,y) in J with y before x in Q} ≤ r(L) − |G(Q) ∩ L|.    (1)

Keep only those reversed pairs, writing Y for their high endpoints.
Delete all high labels outside Y. This preserves every original low
winner. Each retained y now wins. Indeed L−x contains all earlier
low labels and spans every other retained high by the absence of
cross edges. It does not span y. Thus the entire prefix before y
cannot span y either. The restricted rank is r(L), proving (1).

The same proof works when only **earlier** retained highs are
spanned by L−x. More generally each y may use a different set
Dᵧ containing the preceding low labels and spanning the preceding
retained highs but failing to span y. For Y not spanned by L,
the right side becomes r(L ∪ Y) − |G(Q) ∩ L|. The latter test is
exact if maximised for the low deficit by subtracting r(L ∪ Y)−r(L)
from |Y|. Take Y to be all high winners in Q. Use the actual
prefixes as Dᵧ and observe that L ∪ Y contains the basis.

The induced condition cannot just be dropped. Take binary columns
x₁=(1,0), x₂=(0,1), y₁=(1,0), y₂=(1,1), with L the x's.
In order y₂,x₂,y₁,x₁ both diagonal edges reverse, but the winners
are y₂,x₂ and the deficit is one. Even summing the reciprocal
products of the degrees over reversed edges gives 5/4 here.

## Integrate before minimising

Let P be any partial order of known comparisons, K(P) the bases
of its extensions and B the minimum basis for S. Choose any
induced matching Jₜ at each cutoff, constant between successive
distinct costs. Give the directed arc x → y weight w(x,y) equal
to the total length of cutoffs where the pair was chosen. Define
F(P,w) as the minimum weight of arcs to erase to make their union
with P acyclic. Only weighted arcs may be erased.

    min_{H in K(P)} S(H) − S(B) ≥ F(P,w).                     (2)

Indeed integrating the right side of (1) gives the cost difference,
since B fills each low set to rank and all bases have equal size.
The reversed arcs in any single extension Q of P must break all
cycles. Conversely a topological order after erasures reverses at
most the erased arcs. Thus F is the minimum integrated reversal
weight over one common extension. The conclusion also holds for
fractional mixtures of induced matchings separately at each cutoff.
Any packing of cycles with total load on each weighted arc at most
its weight gives a lower bound on F.

One may instead maximise the left side of (1) over matchings
separately at each cutoff **after** choosing Q, then integrate,
then minimise over extensions. Call this value W(P,S). It dominates
(2) for every choice of w. All these are quantities for analysis,
computable by unweighted search once P and synthetic costs are given.

## Why this includes the earlier sweep

At a fixed cutoff take every low-high pair whose centred window
fits strictly inside its pivotal interval as in [the original
test](WINDOW_SWEEP.md#one-sweep-through-a-fixed-cutoff), including
pairs not compared. They form an induced matching in D. Ignore
ties at window boundaries, or use generic scores and cutoffs.

For such a pair x,y with radius b, put C equal to the labels below
t−b. The pair is parallel over C, and x remains unspanned by all
labels up through t+b except x,y. Thus L−x does not span x, but
adding y spans it. Conversely C+x spans y, giving the edge in D.
Consider a second pair x′,y′ with smaller radius. If y′ differs from y then (L−x)+y′
cannot span x. Hence x,y′ is absent, ruling out a shared low
endpoint. The low endpoints are therefore distinct in all cases.
Now L−x′ contains C+x, so x′,y is absent, ruling out a shared high
endpoint as well. For exact boundary issues use weak inclusion of the
outer window with its two endpoints removed in the nonspan test.

Consequently W counts at least every direct mark of the sweep.
For the independent shifted uniforms of that note, the same
[coupling argument](WINDOW_SWEEP.md#real-information-from-a-synthetic-test)
on the minimum compatible cost gives, in its notation,

    Σ_{comparable i,j} E ℓᵢⱼ³/12 ≤ E_S W(P,S),
    E_T E_S W(P_T,S) ≤ Δ + √(n I(G;T)/2).

The second line uses calibrated offsets, fresh independent S in the
inner expectation, and information in nats. The coupling applies to
the minimum compatible cost, so no Lipschitz property of the chosen
matchings is required. In the two-pair example the cutoff graph
contains exactly the straddling private pairs, so (2) attains the
entire loss. This improves the information test but leaves open how
to obtain enough information on arbitrary priors with large Δ.

## Checks

[Lean](../../LinearMatroid/CycleSweep.lean) proves the variable-witness
rank bound from unit increments and diminishing returns, including
restriction monotonicity and the count of surviving low winners.
The integration, feedback optimisation and information statements
are written proofs. The [enumeration](../../scripts/check_cycle_sweep.py)
checks (1), the direct charge, the per-cutoff minimum and W against
the best compatible cost for all 219 labelled partial orders and
24 auxiliary orders on 52 four-label rank tables. Of 273,312 tests,
120 improve strictly over counting only directly forced reversals
in a best induced matching, and 96 improve even over separately
minimising each cutoff.
