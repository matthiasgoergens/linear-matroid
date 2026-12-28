# One sample gives every extension of a cover

[Local samples](LOCAL_ANCHOR.md) batch all colours in two spans
and allow different omissions in overlapping blocks.

In [slot merging](SLOT_MERGE.md) a single hole near the bottom of a
tree can fragment one purchase into a linear number of original slots.
Here we can have **quadratically many touched slots before merging**.
The new loss depends instead on what the rows we want to discard
would add to the *optimised* cost. This does not uniformly dominate
the previous bound.

## The comparison problem

Use n keys with a hidden strict order. There are public groups i of
directed comparison cells. A cell is active if its comparison is true.
Groups can overlap. Let Xᵢ be the active cells in group i. For any
set W of groups write X(W) for the union of their active cells.

Take a known normalised monotone integer submodular cost f on cell
sets. Write g(W) = f(X(W)), r = g(all). Give each group a public
nonnegative benefit wᵢ. We want to maximise

    score(W) = w(W) − g(W).

Only comparisons cost anything. The structural search may be exponential.

**Extension theorem.** Sample groups independently at rate p > 0,
obtaining S. In expected O(n log(2+r/(pn))) comparisons on every
order we can learn the exact cost of **every** W containing S.
In particular we can optimise exactly subject to S ⊆ W. We get
spanning true cells as well as values. No knowledge of r is needed.

**Consequence.** Colour groups independently and uniformly with a
colours. Run the extension algorithm for each colour class as S.
Take the best answer, including the empty choice. For any W define

    eᵢ(W) = max(0, g(W+i) − g(W) − wᵢ)     for i outside W.

For any d < a omit the d largest such penalties (or all if fewer)
and call the sum left over T_d(W). On every run we earn at least

    score(W) − T_d(W)/(a−d)

simultaneously for all W and d. Expected cost is
O(a n log(2+ar/n)). In particular for r = O(n) and fixed a this
is linear. No penalty is assessed for the groups inside W.
One may group many rows together when their decisions should agree.

Indeed at least a−d colours avoid the omitted groups. By diminishing
returns, adjoining one of those colour classes to W costs at most
the sum of its remaining penalties. Take the cheapest such colour.
The running time uses only the marginal sample law for each colour.
Independent memberships across colours are unnecessary.

## Two cell spans suffice

1. Use [cell spanning](CELL_SPAN.md) to obtain P ⊆ X(S) with
   f(P) = g(S). This costs expected O(n log(2+r/n)) comparisons.
2. For each unsampled group i let Cᵢ be its public cells. Use a
   **single** further cell span for the function

       h(A) = Σ_{i outside S} [f(P ∪ (A ∩ Cᵢ)) − f(P)].

   Its summands are normalised monotone integer submodular. Even
   when groups overlap, attaining the full sum forces equality in
   every summand. If Q is the returned set, Q ∩ Cᵢ spans Xᵢ
   conditioned on P.

A spanning subset remains spanning after any common extension.
Hence for every W containing S we can use

    P ∪ ⋃_{i in W minus S} (Q ∩ Cᵢ)

in place of X(W). First replace the sample by P, then replace
the other groups one at a time in any order. This is the reason
for conditioning each summand on the same P.

The second active value is precisely K = Σ_{i outside S}
[g(S+i)−g(S)]. By swapping the membership of each i in the
expectation, for 0 < p < 1,

    E K = ((1−p)/p) E Σ_{i in S} [g(S)−g(S−i)] ≤ ((1−p)/p) r.

Successive removals can only increase each loss. At p = 1 the
second call is empty. Conditional cell spanning with fresh coins
and concavity of the logarithm prove the comparison bound.

## Recovering actual purchases

Use the full public fork graph of [slot merging](SLOT_MERGE.md),
without the preliminary scan. A group is one predicted row, worth
one. A true hit forces its original leaf on the right. Ignore the
left row vertices for now. Keep the public edges from forks to
descendant leaves and to holes. Leaf and fork costs are k and
right row costs are one.

If Z is the selected right set, the cheapest compatible cover costs

    q(Z) = cost(Z) + k · #{forks v : N(v) is not contained in Z}.

This is submodular. Each indicator is one minus the supermodular
indicator of containing a fixed set. For any cell set A minimise
q over right sets containing its forced leaves, obtaining v(A).
This is monotone and submodular by taking intersections and unions
of two optimal right sets. Set f(A) = v(A) − v(∅). By the fork
identity v(∅) equals k times the number of forks and

    g(W) = min over forgiven hole sets R of
           |R| + k · minimum slots covering all hits of W given R.

The huge baseline cancels **before** any comparison bound is used.
Even forgiving all m rows and buying every outsider at its root
costs at most m+k(n−m), so r ≤ kn for integer k ≥ 1.

There is a unique largest optimal right set for each forced list,
since optimal sets are closed under union. If a report inside A
attains v(A), every optimum for A is optimal for the report.
The largest report optimum therefore includes every required leaf.
It is itself feasible for A, so the two largest optima coincide.
This avoids trying to verify a possibly wrong tie break against
unreported comparisons.

For the chosen W decode that largest optimum into R and b slots.
Keep W minus R. The tree theorem bounds the mistakes by b, and
the certified score is at least score(W). Fixed k and a give
expected linear comparisons. Thus at k = 96 a linear margin with
T_d(W) = O(n) for bounded d suffices for [noisy repair](../certificates/NOISY.md)
after choosing a large enough constant. As before, we still need
an appropriate preparation on arbitrary two-basis inputs.

## Binary example with quadratic fragmentation

Take coordinate rows h,x₁,…,xᵣ in that order on the comb of the
previous example. Choose c = floor(r/(10k)) and put u = Σ xᵢ.
The other basis consists of the c vectors u+xⱼ for 1 ≤ j ≤ c,
copies of xᵢ for c < i ≤ r, and a copy of h, over GF(2).
Take c even, restricting to a subsequence of r. On the first c
coordinates the matrix is I+J with J all ones. Its square is I
because J² = cJ = 0. Hence these really are disjoint bases.

Guess the coordinates with empty transcript and fundamental
eligibility. Put the dense vectors first, followed by the copies
of the last floor(r/4) coordinates, then the coordinate basis,
then all remaining copies. Let W consist of the coordinate basis
except those last floor(r/4) rows. Each dense vector hits all but
one of the x rows in W. Every original slot for it is a singleton
because h is a hole. Thus t = Θ(r²). Forgiving h and x₁ through x_c
allows c root purchases, giving g(W) ≤ 1+c+kc. Adding a discarded
row needs at most its copy and its dense hits. In an optimal plan
each dense outsider already costs at least one slot. Its newly
needed row may lie outside its paid nodes, so we must justify
the small marginal separately.

For each dense vector the **only** holes are h and xⱼ. Unless both
are forgiven, every xᵢ with i > c in W needs its own singleton
for that vector, because all its proper ancestors contain both
holes. For sufficiently large r these slots cost more than the
entire displayed feasible plan. Hence every optimum forgives all
c+1 holes. We may take all dense purchases at the root, and adding
a discarded row costs at most k for its copy. Thus T₀(W) ≤
(k−1) floor(r/4), allowing a positive linear score for fixed a
large enough. This is a separation of the two estimates on the
same tree.

## Limit and verification

The discarded groups can each force the same expensive change.
For example in an abstract coverage problem let many zero-demand
rows coexist with √n unit-benefit rows each demanding the same n
resources. A constant number of random colours typically puts a
demanding row in every sample. The empty fallback can then be far
from optimum. Grouping those demanding rows together handles this
particular example. We have no general grouping rule.

[Lean](../../LinearMatroid/RowAnchor.lean) proves the minimised cost is
submodular given the right-side cost hypotheses, recovery of the
largest optimum, simultaneous replacement of any list of groups
and the marginal sum bound. [The checker](../../scripts/check_row_anchor.py)
tests 1,611,061 lifts on small cover graphs, the fair-sample bill
and the three-colour inequality. The comparison algorithm, sampling
and application to matroids above remain written proofs.
