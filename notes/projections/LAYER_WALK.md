# Exact release error as a minimum over nested sets

[Tilting the coins](PILOT_TILT.md) replaces the height term by a square root of the global cyclic height times the ground size. Disjoint uniform blocks attain the resulting error order.

A sparse release asks what would win if the unsampled labels kept
their reservations. Its answer need not resemble uniform selection.
Here is an exact measure of its error against **any binary target**.
The minimizing chain can depend on the sample. Using a fixed chain
instead gives a comparison bound that adds local errors over arbitrarily
many layers, avoiding the repeated global charge in [cyclic pilots](CYCLIC_PILOT.md).

## A walk on a Boolean lattice

Let H be supermodular on subsets of a finite set. Visit intervals
[Lᵢ,Rᵢ] for i from 0 to m. Both endpoints increase by inclusion and
each step changes just one bit of one endpoint. Write fᵢ for the
maximum of H in interval i. A walk chooses nested Uᵢ in the respective
intervals, ending at Rₘ. Charge a step U ⊆ W by

    b(U,W) = max_{U ⊆ Z ⊆ W} H(Z) − H(U).

Assume Rₘ attains fₘ. Then

    min over walks Σ b(Uᵢ₋₁,Uᵢ) = Σ max(0,fᵢ−fᵢ₋₁).             (1)

If L₀ attains f₀ we may also require U₀ = L₀. For the zero-step case
with both endpoints prescribed assume they agree, or insert a repeat
of the interval. Repeated intervals are always allowed.

**Proof.** Greatest maximizers are nested by uncrossing. For the
optional initial condition use L₀ first and greatest maximizers
thereafter. Call the chosen sequence Vᵢ. Any set between consecutive
Vᵢ belongs to at least one of the two intervals, by the single-bit
condition. Thus their walk attains the right side.

For the other direction consider consecutive chosen maximizers V,Y
and arbitrary walk sets U,W. Carry credit

    c(V,U) = H(V) − H(V ∩ U) ≥ 0.

For any Z, supermodularity applied to U and Z ∩ W gives

    H(Z ∩ W) − H(Z ∩ U) ≤ b(U,W).

Apply this with Z = Y. Also H(Y ∩ U) ≤ H(V ∩ U), by uncrossing
V with Y ∩ U and using optimality of V on their union. Together
these give H(Y)−H(V) + c(V,U) ≤ b(U,W) + c(Y,W).
For the same inequality with the first difference replaced by zero,
use Z = V and

    H(V) − H(V ∩ W) ≤ H(Y) − H(Y ∩ W),

by uncrossing V with Y ∩ W and using optimality of Y on their union.
Take the larger inequality and telescope. Initial credit is nonnegative
and final credit zero. This proves (1).

[Lean](../../LinearMatroid/LayerWalk.lean) proves nesting, the step
inequality, the telescoped lower bound and attainment under the
interval bridge condition. Extend a finite walk constantly at its end
to use the indexed interface. The lower bound only needs nested
endpoints, so it also applies to steps changing many bits.

## What the walk measures on an arbitrary matroid

Fix an order, a sum p of q bases, a sample S, and a proposed target
set T of winners. Freeze p outside S. Let c be greedy counts on S in
the q-copy union, with exterior reservations restored. Put y equal
to p outside S, q on S ∩ T and zero on S−T. Define

    H(Z) = y(Z) − q r(Z).

For successive prefixes P of S in cheap-first order use

    L(P) = P−T,         R(P) = E − ((S ∩ T)−P).

Thus a sampled loser must have entered by its visit. A sampled
winner cannot enter before its visit. Exterior labels are free.

**Identity.**

    Σ_{i ∈ S ∩ T} (q−cᵢ) = min over walks Σ b(Uᵢ₋₁,Uᵢ).         (2)

The cost on a layer W−U is exactly the maximum excess of y over
q times rank on that layer after contracting U. A single maximum
within each layer handles all its overlapping constraints.

To verify the identity, greedy takes c(P) copies on prefix P.
The matroid union rank formula after contracting the frozen copies
gives

    c(P) = min_Z [q r(Z) − p(Z−S) + q |P−Z|].

Consequently q|P ∩ T| − c(P) is the maximum of H(Z) minus q per
violation of L(P) ⊆ Z ⊆ R(P). Add each missing mandatory loser
and remove each forbidden winner. Each edit loses at most q in H,
so the maximum is exactly f(P). Its initial value is zero, attained
at empty, and its final value is H(E), attained at E. The latter
uses c(S) = p(S). The positive steps are precisely the missing
target copies, proving (2). If S is empty use a repeated interval.

[The independent check](../../scripts/check_layer_walk.py) compares
the optimum walk by dynamic programming with direct enumeration of
sums of bases. It covers all 68 labelled four-element matroids with
two and three copies, all exterior assignments induced by feasible
forecasts, all samples and all binary targets on the sample. The
35,190 cases use label order, sufficient by relabelling.

### Using a flag without knowing the sample

Take any ordered partition X₁,…,Xₜ of E with the following property.

    If a nonmember of T is cheaper than a member of T,
    its layer index is strictly smaller.

This allows interleaving between layers. For each P take all layers
through the last sampled nonmember seen so far, using empty if none.
No unvisited sampled member of T lies in that prefix of layers.
End at E, appending a repeated final interval if needed. We can
refine the jumps through intervening layers for an upper bound, since

    b(U,W) ≤ b(U,V) + b(V,W)        for U ⊆ V ⊆ W.

Indeed uncross any Z in [U,W] with V. This also handles empty S.
Thus we may charge each layer exactly once. The partition and T
are for analysis only.

## Expected error and the algorithm

Assume now 0 < pᵢ < q, q fixed, and Bernoulli sampling at rate δ.
On each layer X let r_X be rank after contracting previous layers,
g_X its size, and h_X the number of strict inclusions in a longest
chain of cyclic flats of that slice. Set

    A = Σ_X max_{Z ⊆ X} [p(Z) − q r_X(Z)],
    B = Σ_X [|T ∩ X| − r_X(T ∩ X)],
    C = Σ_X h_X √g_X.

No feasibility of p inside a slice is assumed. Write G for the true
basis. Predict winners by positive vote, forcing each label's own
inclusion as in [cyclic pilots](CYCLIC_PILOT.md). The expected Hamming
error against G is at most

    (q+1)|T △ G| + 2(1−δ)A/δ + 2qB + 2qC/√δ.                    (3)

For a layer the mean y is (1−δ)p + δq 1_T. Its maximum mean excess
is bounded by that layer's contributions to (1−δ)A + δqB, since
nullity is monotone. Adapt the [coin covariance argument](CYCLIC_PILOT.md#recombining-the-true-basis-with-the-forecast)
to the layer with no truncation. Take the cyclic core of the greatest
maximizer of y(Z)−q r_X(Z). This is still a maximizer, since y is
nonnegative and at most q per label. Orient each coin to increase y.
The core grows monotonically. The length in strict inclusions of a
longest cyclic-flat chain ending there lies in [0,h_X] and increases
whenever a label enters. Conditioning on the other coins bounds the
expected centred contribution by q times the covariance of this
length with the sum of oriented bits. This is at most q h_X √(δg_X).
This argument works with loops and coloops too. Summing and applying
(2) bounds the expected missing target copies by
(1−δ)A + δqB + q√δ C.

Mass on sampled nontarget labels equals the missing mass plus
p(S)−q|S ∩ T|, whose expectation is δq(r(E)−|T|). A wrong sampled
sign against T costs at least one unit. Divide by δ by inclusion
conditioning and add |T △ G|, giving (3).

Take F = (1+log* n) ⌈log₂(2(1+log* n))⌉², n ≥ 2, and δ = 1/F.
Solving on the sample costs expected O(n) comparisons by
[sparse count repair](../repair/PRICE_ROUNDS.md) with zero forecast
on the released copies. Shared extrema decode all votes in expected
O(n) more. Repair the predicted mask exactly by the same sparse bound.
This gives an always correct expected comparison bound

    O_q(n + F |T △ G| + F² A + F B + F^(3/2) C).                (4)

Minimize over all compatible T and flags on the actual order. There
is no price for finding the witnesses because the algorithm never
uses them. Only the unweighted matroid and p are needed. For the
[balanced case](../prediction/FLAT_GAME.md) take q = 2 and p all ones.

## Many successive layers

Take t ≥ 2 blocks of 2m labels, m ≥ 4. Impose cumulative capacities
jm + sⱼ through block j, with s₀ = sₜ = 0 and internal sⱼ alternating
between 1 and 2. Visit blocks in order, with arbitrary internal orders.
Use p all ones, feasible by taking complementary halves in every block.

Each slice is uniform of rank m + sⱼ − sⱼ₋₁. Indeed an earlier prefix
can fill its quota, and no later quota is smaller. With T = G the
block flag is compatible, B = 0 and

    A = 2 Σ max(0,sⱼ₋₁−sⱼ) ≤ 4t,        C = t √(2m).

Thus m ≥ F³ suffices for expected linear comparisons regardless of t.
Each proper block prefix is a cyclic flat. It spans nothing later,
and the capacity can still be attained after omitting any one member,
by filling the earlier blocks successively and using the spare labels
in the affected block. Its global slack is at most four. Hence one
global near-tight chain can be arbitrarily long, while each local
height is just one. The example is itself nested and has a separate
elementary algorithm. It illustrates the accounting improvement.

The same conclusion holds without uniformity for layers of size at
least F³ and bounded cyclic height, provided A = O(n/F²),
B + |T △ G| = O(n/F) and the compatibility condition holds. The
global matroid can have extra dependencies across the layers.

## Remaining gap

For singleton layers C vanishes but A can be linear. For one large
layer A vanishes but the order may force many mistakes in T or high
cyclic height. The exact identity permits choosing the walk **after**
seeing S, whereas (3) uses a fixed flag. Finding a low expected
walk cost on hard instances, or extracting a useful partial report
when that cost is large, remains open. The probabilistic and matroid
arguments above are written proofs.
