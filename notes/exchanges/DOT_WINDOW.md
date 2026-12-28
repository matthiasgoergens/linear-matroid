# When thousands of new exchanges cost no pairs

[Rematching with partial orders](DOT_REACH.md) changes the orders
for each Hall test. After k exceptions an acyclic graph of routes
between columns of height h gives at most (1+h)k lost pairs.
This also works with the unresolved edges of a transcript.

After removing exceptions, an exchange graph can acquire a complete
bipartite graph of new reversed exchanges. Even so, the canonical
matching may stay entirely inside the old components. Here is a
sufficient test using only the two orders and **old** exchanges once
the surviving sets are fixed.

Use the [one-sided reduction](TWO_HOP.md). G = I ⊔ X and H = J ⊔ Y
are complementary bases of size d, optimal under P and Q respectively.
We have put aside t ≤ k labels on each side. In A = M / I ∖ J,
X and Y are the P and Q bases. Call the surviving reversed components
at H columns. A canonical dot (x,y) in A already respects the old
G components, so it costs us a pair only if it crosses columns.

## A quick test

In the full exchange graph at H, mark the X neighbours of J and
the Y neighbours of I. Let a be the **earliest marked X in P** and
b the **latest marked Y in Q**. If either is absent there are no
crossing dots. Otherwise every crossing dot satisfies

    P(x) ≥ P(a),    Q(y) ≤ Q(b).

In particular suppose each column has equally many X and Y labels.
If every column either has all its X before a or all its Y after b,
**no dot crosses**. Each column needs as many outgoing as incoming
dots. More generally sum over columns the smaller of their late X
count and early Y count. This bounds the number of crossing dots in
the balanced case.

## A sharper test, including unbalanced columns

List candidate edges u → z with u a marked Y and z a marked X in
different columns, P(z) < P(u) and Q(u) < Q(z). One may intersect
this list with the [two-step neighbourhoods](TWO_HOP.md), or use
just the actual new reversed edges crossing columns if available.

In each column C count

* L(C) distinct x in X ∩ C with P(z) ≤ P(x) ≤ P(u) for some
  candidate incident with C,
* R(C) distinct y in Y ∩ C with Q(y) ≤ Q(u) for some
  candidate incident with C.

Writing X(C), Y(C) for the two population counts, the loss including
the t pairs set aside is at most

    t + Σ_C min( L(C) + Y(C) − X(C), R(C) ).

Indeed let out and in count dots leaving and entering C, oriented
from X to Y. Internal dots cancel, giving in = out + Y(C) − X(C).
We prove out ≤ L(C) and in ≤ R(C) below. Sum the better bound on in.
The bound counts discarded dots, so rematching can still improve it.

### Why only marked endpoints?

If u → z is new at Y in A and crosses columns while reversed,
it was absent at H. The old support of z lies in T ∪ J for T = Y−u.
It meets J since T ∪ I does not span z. Also some i in I has u in
its old support. Otherwise T ∪ J spans T ∪ I and z, impossible
because both T ∪ J and T ∪ I have rank d−1 and adding z to the
latter raises rank. This proves the two marking rules.

### Why the order window?

For a dot (x,y) use the [dot cut proof](DOT_CELLS.md) at Y.
Contract the strict Q prefix before y and strict P prefix before x.
The two endpoints become parallel nonloops. In the cut proof only
outsiders z in those prefixes or equal to x need their supports
checked, and only support members u outside both prefixes matter.
Since Q(u) ≤ Q(z), such z cannot be in the strict Q prefix. Hence

    P(z) ≤ P(x) ≤ P(u),    Q(y) ≤ Q(u).

The exchange reverses since u and z are distinct. If none of these
exchanges crosses a specified cut, the parallel nonloops lie on
the same side. Use first the cut isolating the column of x, then
the cut isolating the column of y. The two witnesses can differ.
This gives both bounds and the quick test.

## A binary stress test

Take m ≥ 1. Write X in groups (aᵢ, s, cⱼ), Y in groups (αᵢ, σ, γⱼ),
with m labels in each outer group. Add one exception g to X and
h to Y. Use G as coordinate basis. The Y rows on X are

    αᵢ = aᵢ,     σ = s + Σ aᵢ,     γⱼ = cⱼ + s.

In the full representation also add g to the σ row and put
h = g + Σ aᵢ. Thus in H coordinates

    aᵢ = αᵢ,   s = σ + h,   cⱼ = γⱼ + σ + h,   g = h + Σ αᵢ.

All sums are binary. Read each group in index order and use

    P = g, a, s, σ, c, α, γ, h
    Q = h, α, a, σ, s, γ, c, g.

Each basis support precedes its outsider in the appropriate order.
After removing g,h both old reversed graphs consist of exactly the
diagonal pairs. In A contract g and delete h. Now s = σ + Σ αᵢ
and cⱼ = γⱼ + σ + Σ αᵢ, so Y still wins in Q. Every αᵢ gains
reversed edges to s and every cⱼ. There are m(m+1) extra edges,
touching **every** column. Restricting the old two-step paths to
reversed edges would leave each root trapped in a single pair.

Yet only s,c are marked on X and only α on Y. Every a precedes s
in P, and σ,γ follow all α in Q. The quick test certifies zero
crossings. This is a limitation of bounding loss by the size of
the affected region, not a lower bound on optimisation.

## Checks and scope

[Lean](../../LinearMatroid/DotWindow.lean) checks the rank argument
(`contacts`), the crossing witness for any cut (`crossing`, apply
to the transposed dot) and the summed inequality for any choice
of columns paying at the X end (`bill`). The minor setup, choice
of cheaper side and binary construction are written arguments.
Run `python3 -B experiments/dot_window.py` for the family and
`python3 -B experiments/two_hop.py` for 2,500 seeded binary refits.

The test compares two hypothetical orders. It does not give a
comparison procedure forcing a small sum for all possible orders.
