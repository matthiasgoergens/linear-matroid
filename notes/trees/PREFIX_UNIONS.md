# Crossing quotas at every level of a tree

At each internal node divide its children into d ordered lists. A row
at that node may take **any union of one prefix from each list**, with
empty prefixes allowed. The row contains all leaves of every child
taken. The lists are public, local to the node and unrelated to the
weight order. Different nodes can choose their lists independently.

**Theorem.** If the independent sets of a matroid are given by upper
quotas on such rows, its minimum basis takes expected O(n log(2d))
comparisons on every input. A fixed number of such hierarchies on the
same ground set works too. The trees may be arbitrarily deep. We
assume the quotas describe a matroid. Unweighted work can be exponential.

For d = 2 think of children on a line with a central divider. Read
both lists away from it. All intervals touching the divider are
allowed, with no bound on the number of crossings. More generally,
at each node we can allow intervals stabbed by a fixed number of
public child positions. Use a separate hierarchy with the same tree
for each stab index, putting the stabbing child at the start of one
of the two lists and allowing empty lists.

The useful part for arbitrary matroids is stronger. The procedure
never sees the rank function or the list of active quotas.

## Turn full rows into a hidden chain

Take any matroid, a public hierarchy on m of its labels, and a
tolerance δ > 0. Each node may use any subfamily of its permitted
rows. Call y covered when a containing row S was full before y arrived
in the true cheaper-first order, i.e. the earlier elements of S
already had rank r(S). Use strict priorities with a public tie break.

**Test.** Oδ(m log(2d)) deterministic comparisons suffice so that
some Z of size at most δm satisfies, for every consistent order Q,

    |G(Q) ∩ covered| ≤ r(Z).

Here G(Q) is the global greedy basis. The *same* comparisons serve
all choices of matroid and subfamilies, with possibly different Z.
This permits choosing a hidden quotient as in [crossing prefix
covers](CROSSING_PREFIX.md#paying-for-shared-defects-once).

At a node and each time k take the union of the rows there already
full by time k. This union is full by k. Its earlier labels span each
of its constituent rows. These unions are nested as time advances,
and each is again a union of d prefixes. Across nodes they are
laminar since a parent row takes a child whole or misses it entirely.
Every originally covered label is still covered by the hidden family.

Apply the [common mask argument](TREE_SPANS.md#full-nodes-in-a-completely-arbitrary-matroid)
to this hidden laminar family. In detail, take W to be the uncovered
leaves for the new family. Mark each hidden row spanned by its W
members. Every covered y has a smallest marked row S(y) containing
it, with all W members of that row cheaper than y. Use either
occurrence for duplicate rows. To get the rank charge it suffices
to certify

    b < y    for every b in W ∩ S(y)

outside a set of δm exceptional endpoints. Indeed after contracting
that set these witnesses prevent every covered promotion. The
difficulty is that even the laminar family is unknown.

## Two kinds of price search

Use the public [binary-scale paths and packs](TREE_PRICES.md#paths-and-their-inputs)
on the **original** tree. Leaf rows can cover only loops and need no
comparisons. Unary nodes can be suppressed by moving a full-child row
to the child itself as its full row. For a path P the inputs are the
child groups hanging off it. At each node the child on P immediately
below it, when present, is called the spine child.

The following searches all use the input representatives before
forming the output packs of P.

1. Run one search for the entire path. It handles rows containing
   the spine child of their node, and all rows at the bottom node.
   In each of d lists concatenate the hanging groups in their given
   order, visiting attachment nodes **bottom up** and omitting the
   spine children. Each handled row is a union of prefixes of these
   d lists. Indeed it takes all lower groups, a prefix in each list
   at its own level, and no higher groups.
2. At each nonbottom node run one separate search just on its
   hanging groups. It handles rows omitting that node's spine child.
   Each such row uses only prefixes of those groups in their original
   lists. These separate searches prevent a row that skips the spine
   from disrupting the path order.

In each search put a hidden price on an input group U. Use the
minimum, over marked rows handled by that search containing U, of
the most expensive W member of the row. Use bottom for the maximum
of an empty set and infinity for an absent minimum. Prices are
nondecreasing on each list by the prefix property.

For a required comparison b < y use the search handling S(y).
Let U and V be the input groups of b and y there. Since every
handled row contains entire groups, both groups are in S(y).
By minimality of S(y),

    max(W ∩ U) ≤ price(U) ≤ price(V) = max(W ∩ S(y)) < y.

No ordering between the two public lists of U and V is needed.
The search uses **one retained chain shared by all d lists**.

## Why rounding and the budget survive

Use exactly the two partitions into packs in [tree comparisons](TREE_PRICES.md#summarising-a-group-in-both-directions).
The upper cut at a merge is the maximum W member of the union
being merged. For lower packs consider only y assigned to rows at
strict ancestors of the path top. All such assigned rows contain
the entire top. Thus the smallest marked row among those ancestor
rows is the same for all those y. This supplies the single common
lower cut throughout that merge run. In particular the lower
representative arriving for y at the search handling S(y) still
exceeds max(W ∩ S(y)), unless y was charged at a straddling pack.
The upper representative for b is at most max(W ∩ U) unless b was
charged. This argument uses only whole-child containment and hidden
laminarity. The search at a node omitting the spine uses the same
packs as the path search.

At a [population restart](TREE_PRICES.md#a-chain-with-a-changing-comparison-budget)
with M distinct keys, let m_i count the keys from list i. Guess
a monotone price vector on each list separately, using cuts in the
same M-key order. The number of possibilities is at most

    product_i binom(M + m_i, m_i)
        ≤ binom((d+1)M, M) ≤ (e(d+1))^M.

The first inequality just forgets the counts when choosing M objects
from d disjoint pools. Ranks and gap trees still cost at most 3M
bits. The truthful record survives by the same retrospective splits.
After at most M arrivals the log mass is at most
(4 + log₂(e(d+1))) M. Use a search budget of

    B = K (j+1)² ceil(4 + log₂(e(d+1)))

bits at band j. Then at most M/(K(j+1)²) truthful boosts occur.
Every other representative links to a retained key on its own side
of its hidden price, certifying the displayed comparisons through
the shared chain. Each input group participates in at most two
searches. Thus the sums of prefix volumes and search costs in
[the accounting](TREE_PRICES.md#accounting-even-on-a-comb) gain
at most a factor two from repetition. The two straddling packs
per merge are charged just once. Choosing the cutoff J and K as
functions of δ gives the test.

## Exact optimisation

Every circuit violates some quota. For circuit C and violated row S we have
C ⊆ S and r(S) = |C|−1, since all proper subsets of C are independent. Thus every
greedy loser is covered, using its fundamental circuit. With k fixed
hierarchies take δ = 1/(96k) and predict by any common extension.
At most n/96 false positives survive by the test.

Restrictions erase labels. For contractions fix a basis of the
contracted set and subtract its occupancy from every quota before
erasing. Empty children disappear without disturbing the list
orders. A surviving unary row can be moved down as above.
Complementing a prediction for the reversed primal order handles
dual minors. Apply [fresh prediction and repair](../repair/PREDICT.md).
This proves the theorem.

## Two lists can require unbounded fractional tree load

Take slots 0,…,4t−2 and t jobs, job i allowed in

    I_i = [2i, 2i+2t],     0 ≤ i < t.

The matroid here is dual to the transversal matroid of slots
matchable into jobs. A set X is independent precisely when the
remaining slots can accommodate every job. Indeed the jobs can
all be matched at their distinct starts. By Hall, for each nonempty
job subset J we require

    |X ∩ union(J)| ≤ |union(J)| − |J|.

All intervals contain 2t, so every union is an interval through
that point. Two lists suffice. For each i, I_i is a circuit and
a flat. To leave just one slot of I_i available, give it to i.
Every earlier job can use either of its first two slots, and every
later job either of its last two. These private pairs are disjoint
and outside I_i, so losing any one further outside slot still works.
Deleting all of I_i clearly prevents a matching. This proves both
claims.

A structural row covering circuit I_i must be I_i itself by flatness.
They cross pairwise and share 2t. Every laminar tree covers at most
one of them, so even a [fractional cover](TREE_SPANS.md#a-minor-stable-sufficient-condition)
needs load at least t at that slot.

To minimise the total cost of the occupied slots, run the dual
problem in reverse cost order and complement. Once the slots are
known any feasible assignment suffices and takes no cost comparisons.

The same Hall proof works for arbitrary interval jobs with a full
assignment. Split each union into interval components, using the
quota for the jobs in each component separately. Thus a bounded
number of stabbing points suffices. The general problem of arbitrary
interval jobs is still open in this argument. A naive recursion at
the median slot can charge the same slot at every level.

## Proof scope

[PrefixUnions.lean](../../LinearMatroid/PrefixUnions.lean) verifies
monotonicity, saturation and coverage of the hidden unions, inheritance
of prefix implications and the spine ordering step. The public path
algorithm, packing budget and application to matchings are written
proofs, using the [earlier formalised pieces](TREE_PRICES.md#verification-scope).

Run `python3 -B scripts/check_prefix_unions.py` to exercise hidden unions and
both types of search on 500 random trees with binary rank oracles,
and the private-slot construction for t from 1 to 13. The checker
tests the price inequalities, not the exponential forecast routine.

[Persistent prices](RANGE_RELEASE.md) now give expected O(n (1 + log* n))
comparisons for arbitrary job windows without a stabbing hypothesis.
