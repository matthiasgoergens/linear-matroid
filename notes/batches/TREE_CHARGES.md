# A tree of charges for arbitrary suspect lists

[Slot merging](SLOT_MERGE.md) allows dropping rows to unlock
previously ineligible nodes of a fixed hierarchy.

[Adaptive trees](ADAPTIVE_CHARGES.md) allow both the retained rows
and their hierarchy to depend on the order, with a forecast penalty.

Suppose many rows have ten common suspects and each department
adds two more of its own. We'd like to pay ten once, plus two per
department. Paying twelve per department would count the same ten
over and over. The following method lets us use any hierarchy of
rows, even when the matroid itself has no laminar structure.

## The rule

As in [the prefix lemma](../certificates/SELF_WITNESS.md), extend a comparison
transcript P to a guess p with minimum basis H. Close P and the
fundamental exchange arcs of H transitively to get F. Every F
extension gives H. Write q for the true order, cheap first.

A hit of row x is a cheaper outsider y that can exchange with x at
some legal prefix of P and satisfies x F y. Write N(x) for the hits.
Exactly one part of the test is hidden, the comparison of y with x.

Choose any set S of rows and a rooted tree whose leaves are S.
For each outsider y take the maximal subtrees consisting entirely
of rows x with x F y. Call these the **slots** of y. Every hit
belongs to exactly one slot, determined by its row.

**Theorem.** The erroneous rows in S can simultaneously be assigned
to hits of their own, with at most one assignment per slot.
There is no bound on list sizes or tree depth. In particular if
each outsider's row predecessors form a subtree, we get the
conjectured injection into distinct hits for S.

There is a useful generalisation. Replace x F v in the subtree
test by eligibility A(x,v) increasing along F in v. Require all hits
to be eligible and any eligible cheaper possible outsider partner
to be a hit. A public choice admits v unless some outsider y equal
to v or following it in F is a possible partner of x without x F y.
One may ignore pairs already known not to reverse. This lets a
subtree include rows that could never spend that slot themselves.

## A linear comparison algorithm even with quadratically many slots

Fix the tree and public eligibility. Make a bipartite proposal graph
on S and the slots. For each possible hit pair propose that the row
is cheaper than the outsider, using its unique slot. Active edges are
exactly the hits. Let τ be the minimum cover cost with unit rows and
cost k per slot.

Apply [grouped pivot descent](GROUPED_PIVOT.md) with fixed positive
integer k and fixed ε > 0. Each row meets at most one slot of a
given outsider. Thus we use expected O(n) comparisons, counting
original labels. Keep all uncovered rows W and let b be the number
of covered slots. By the theorem the actual number of mistakes in W
is always at most b, and

    E[|W| − k b] ≥ |S| − (1+ε) τ.

In particular at k = 96 a linear expected gap between |S| and τ on
every two-basis input suffices by [noisy repair](../certificates/NOISY.md), using
small enough fixed ε. Finding a preparation and tree that guarantee
such a gap remains open. We allow arbitrary unweighted work, and
the tree must be fixed before the cover run. The guarantee does
not optimise over trees with knowledge of the true order.

## Proof

Number tree levels starting with zero at the leaves, padding paths
as necessary. For each row x score each label v by one plus the
highest level of a block containing x entirely eligible for v.
Score zero if x itself is ineligible. Scores increase weakly along F.
For this row alone take the F extension t_x sorting by increasing
score and breaking ties by p.

For an error x scan its true prefix in order t_x until the first
label y that makes x dependent. By the prefix lemma a hit has been
scanned by then. So y has positive score. It is a cheaper possible
outsider partner, hence a hit by eligibility.

Suppose x and z charge the same slot of y with x cheaper than z.
The scores of y agree, say at level k plus one. Every label v
scoring at least this much for z has the same score for x, since
the two paths coincide from level k upwards. Thus every v before
y in the x scan is also before y in the z order. Also x precedes y
in the z order by x F y.

By rank symmetry y is spanned by the scanned prefix at x together
with x. All these labels are cheaper than z and precede y in its
scan. Thus y was already spanned before it allegedly triggered z.
This proves the theorem.

## A second rule using the true order

Here is another way to score labels, useful once short lists are
known. Take any F extension p as the priority order, later labels
having higher priority. For each row x, score v by the highest
priority of a hit of x equal to v or preceding v in F. Use positive
priorities and zero for the empty maximum. The same trigger argument
assigns each error to a hit.

**If x and z both charge y and x is cheaper, z has a higher-priority
hit w that x lacks.** Indeed y has its own priority in both scans.
For a collision some v before y at x must move behind y at z, by
the rank argument. Its score at z is at least y's priority and
strictly greater than its score at x. A hit attaining it is absent
at x and cannot be y itself.

Consequently one may pay once per distinct nonempty prefix of the
hit lists written highest priority first. For each y one may even
group rows hitting y into chains in which the higher-priority sets
only shrink as the rows get dearer, paying once per chain. The
first version needs no comparisons between rows. For fixed list
length bound d, d+1 batched minima searches reveal all lists of
length at most d and allow free optimisation of the prefix count
over F extensions. The chain variant requires evidence of the
relevant row order.

## Example with a cycle

Start with the [binary example](../certificates/SELF_WITNESS.md#a-separation-from-marking).
Its two row groups E₁,E₂ have private suspects u₁,u₂. Add b fresh
coordinate rows h and for each a new outsider w = h + u₁ + u₂.
Put the new outsiders first in q and their coordinate rows last.
Keep H first in p and the old public comparisons. The outsiders
still form a second basis, since the old outsiders recover u₁,u₂
and each new column then recovers its fresh coordinate.

For x in Eᵢ its hits are uᵢ and all b new columns. Each is a
fundamental exchange possible after the other coordinate rows.
The old exclusion of the same-side z columns still holds since
every added column projects onto Eᵢ as uᵢ, killed by the required
prefix. The opposite-side z columns remain cheaper possible partners
outside F, using the same old witnesses.

On S = E₁ ∪ E₂ the two children of the root suffice. Each new
column has one root slot and each uᵢ one child slot. The allowance
is b+2 instead of 2(b+1) for separate lists. Meanwhile the old
[single-order test](../certificates/SELF_WITNESS.md#many-hits-and-a-cycle-obstruction)
would have to put each unpaid z before the opposite private suspect.
Together with the two public chains this makes a cycle when both
sides have an unpaid z. This separates these certificates on the
given transcript, without claiming a lower bound on other methods.

## Verification

[Lean](../../LinearMatroid/TreeCharges.lean) proves the general collision
test, tree assignment and stronger chronological priority rule as
`TreeCharges.transfer`, `tree` and `priority`. The priority theorem
uses p itself. Any F extension can take its place since H stays fixed.
The algorithm, application and example are written arguments.
