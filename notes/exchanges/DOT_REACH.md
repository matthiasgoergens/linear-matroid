# Rematching with partial orders

[Testing incompatible pairs in one scan](CONFLICT_SCAN.md)
allows cycles. A shared set of blocking labels costs its marginal
rank once. Sampling columns handles bounded competition even
when each competing column is arbitrarily large.

A single order can give a bad canonical matching. To prove a good
matching exists, use a different pair of orders for **each Hall test**.
This changes the [order window](DOT_WINDOW.md) into directed reachability.
Only compulsory comparisons enter the graph.

After k exceptions, suppose the directed graph on columns described
below is acyclic with longest path h edges. Then at most **(1+h)k**
pairs are lost. If the columns balance, the only loss is the pairs
set aside in the reduction, even for arbitrarily long paths.
One can use this test with actual inversions or with the unresolved
edges of a comparison transcript.

## The graph

Use the [one-sided reduction](TWO_HOP.md). On the surviving labels
X ⊔ Y we have matroids A,B with bases X in A and Y in both, each
of size n = d−t with t ≤ k. In A the two optimal bases are X and Y
under the two orders respectively. In B the second optimum is Y.
Call the surviving components at the original first and second bases
rows and columns. We allow coarser partitions too.

Make two precedence DAGs P,Q on the surviving labels. Use reflexive
reachability ≤P, ≤Q. Arcs must respect the corresponding true
orders. Start with the following compulsory arcs.

* P includes every exchange x → y at X in A.
* Q includes every exchange y → x at Y in **A**.

For the actual inversion version include in P every y → x with y
earlier in the first order, and in Q every x → y with x earlier in
the second. This forces each A exchange at X crossing rows into Q,
and each B exchange at Y crossing columns into P.

**Transcript version.** Instead, take rows and columns using all
unresolved exchanges at the two original bases after exceptions.
Include known comparisons in both DAGs. Again the two cross-part
requirements hold. The output pairs in this version are incomparable
in the transcript. We will not need to know which way they compare
in the two particular completions. Given the two candidate bases and
the refitted sets, both DAGs can be built without another query.
One may enumerate all compatible refits if necessary. Adding other
forced arcs is optional.

A regular edge joins x in X to y in Y if they share a row and column
and neither y ≤P x nor x ≤Q y. A **route** from y to x requires
the same row and

    y ≤Q u → z ≤P x

where u → z is an exchange at Y in A crossing columns, and u is
not ≤P z. The intermediate labels need not belong to the row.
The middle arc must be new relative to B. Thus one may substitute
the [old contact test](DOT_WINDOW.md) to overestimate these arcs.

**Theorem.** There is a perfect matching using regular edges and
routes. A route inside
one column may fail the nonprecedence test. Count it as an error
in that case.

## A different order for every test

Fix one row and a subset D of its X labels. Form

    E = {z : z ≤P x for some x in D},
    T = {y : y ≤Q u for some middle arc u → z with z in E}.

Here T ranges over the whole ground. Its Y members in the chosen row
are exactly the route neighbours of D. Both E and T are predecessor
closed in their own DAG. Stably put E first in the first order and
T first in the second. Both orders still respect their DAGs, hence
preserve the optimal bases. In particular this construction needs
no guesses about the order within E or T.

Take the canonical dots of the new orders in A. They stay within
rows because all exchanges at X crossing rows are forced forward
in Q. They satisfy the two nonprecedence conditions by inversion.
A dot x,y from D that crosses columns needs a crossing exchange u → z
at Y with z no later than x in the new first order and y no later
than u in the new second order, by the [window lemma](DOT_WINDOW.md).
It reverses, so u is not ≤P z. Therefore z belongs to E, u belongs
to T and y belongs to T.

Thus every image is a regular neighbour or a route neighbour of D.
The route may lead to **another** member of D. The images are distinct,
which is enough for Hall's theorem. Apply it inside each row. Rows
are balanced by the original dot theorem in A. This proves the
matching claim. It does not assert one common reordering gives all
the desired pairs.

## Counting errors

Draw a directed arc from the column of y to the column of x for
every route y to x that is not regular, **including self-loops**.
Discard all such pairs from the matching. For any integer potential
v on the columns the number discarded is at most

    Σ_X v(col x) − Σ_Y v(col y)
      + Σ_discarded max(0, 1 + v(col y) − v(col x)).

Indeed regular pairs give zero potential difference. Each discarded
pair pays at least one after the correction. The unknown correction
can be upper bounded by a maximum weight matching on the routes.
For an acyclic graph use longest path ending at each vertex, giving
values in [0,h] and no correction. This also explains why a within-
column route that is forbidden must be treated as a loop.

The potential difference is at most hw, where w is the rank of the
ordinary restriction to X ∪ Y minus n, at most t. Indeed optimise B
in the first order. Its improving exchanges at Y stay in columns,
so the [zero crossing lemma](IMPROVING_CUTS.md) gives exactly the
Y population in each column. Its answer and X are both contained
in the greedy answer of the ordinary restriction in that order.
Thus at most w replacements turn one into the other. Adding t gives
the opening bound. When columns balance, the difference is zero.

## A star where all the old dots fail

Over the binary field take G = {g,x₀,…,xₘ} as coordinates, m ≥ 1.
Put h = g + Σ_{i>0} xᵢ, y₀ = x₀ + h and yᵢ = xᵢ for i > 0.
The other basis is H = {h,y₀,…,yₘ}. Put G first in the first order
and H first in the second. Within X use 0,1,…,m and within Y use
0,m,…,1. Remove g and h. The original surviving columns are the
diagonal pairs since x₀ = y₀ + h. There is one row.

In A contract g and delete h. Now x₀ is the sum of all Y.
The first dot sends x₀ to y₁. After processing x₀,…,xᵢ₋₁,
the remaining sum of yᵢ through yₘ together with y₀ is known.
For 1 ≤ i < m the Q prefix must reach yᵢ₊₁ to span xᵢ, since
before then both yᵢ and yᵢ₊₁ are missing and only their combined
contribution is known. Finally xₘ maps to y₀. Every dot crosses.

Yet the only middle arcs go from positive yᵢ to x₀. Neither DAG
has a path of positive length between distinct members of the
same shore. All routes point into column zero, and every column
balances. The theorem recovers all m+1 pairs. This example also
has a direct diagonal solution. It separates the test from counting
broken canonical dots, not from every previous matching method.

## Verification and remaining question

[Lean](../../LinearMatroid/DotReach.lean) proves preservation of winners,
the simultaneous exposure for each D, the duplicate-free image
statement for Hall, and the potential inequality including loops.
The final application of Hall, the reduction
to two minors and the imbalance estimate are written arguments.
Run `python3 -B experiments/dot_reach.py` for the star and
`python3 -B experiments/two_hop.py` for 2,500 seeded binary refits.
The latter checks the reordered images for sample subsets of every
row and constructs a full matching in the augmented graph.

For [adaptive prediction](../adaptive-tests/ADAPTIVE_BALLS.md) we still need a cheap
way to ensure small cells and few discarded pairs for relevant pairs
of completions. The theorem does not bound the cost of that preparation.
