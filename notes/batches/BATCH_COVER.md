# How far is a proposed basis from one legal batch?

[One contraction](RANK_BATCH.md) charges all roles together at the rank of their union and permits new fundamental supports. This can save a linear term.

[Reserving two assignments](MIDDLE_PILOT.md) charges the extra error to marked pairs enclosing an unmarked gap.

[Sampling the endpoints](TRIPLE_SAMPLE.md) removes the trimming error and charges a growing multiplier only to the middle labels.

[Trimming both sides](TRIPLE_TRIM.md) optimises ordinary covers with a surcharge for middles and for simultaneous runs of marked extremes.

[Binary equations](PARITY_COVER.md) let us choose the middle labels too, at the cost of extra constraints from odd collections of triples.

Suppose we have a basis W and a strict partial order P of learned
comparisons, closed transitively. The true cheap-first order w extends
P and gives minimum basis G. **We need neither G nor a witness order
for W to run the test.** In fact W can be impossible under P.

For each fundamental exchange y → z of W (replace y in W by outsider
z), propose that every strict P-predecessor x of y precedes z.
Call the triple bad if

    x P y,    W − y + z is a basis,    w(x) ≥ w(z).

Include x = z. These are the two-step inequalities from the
[exact batch test](BATCH_GRAPH.md). They ignore an improving exchange
as long as z still comes after every known predecessor of y.

Let D be the [maximum number of newly won labels](../boundaries/FRONT_EXACT.md)
in an independent batch under P. Each label has an old and a weakly
earlier new position. Every mixture must be a strict extension of P.
D takes no further weight comparisons to compute.

## The bound

Cover every bad triple by x in A, y in B or z in K. Take B ⊆ W and
K outside W. Put C = B ∪ (A − W) ∪ K. Then

    |(W − G) − A| ≤ D + r(C).                                  (1)

More precisely, all but at most r(C) of these missed labels are
**simultaneously switchable**. In one batch each such label wins
exactly when it takes its new position, independently of every
other choice. The batch is an existence witness. We never need
to find its endpoints.

**Proof.** Number w from 1. First make an auxiliary starting order u
by sorting on (g(x), w(x)), where

    g(x) = max({w(d) | d outside A, d = x or d P x} ∪ {0}).

The first coordinate is monotone on P. It equals w outside A and
never exceeds w. No label outside A loses an earlier competitor.
Hence every member of (W − G) − A still loses by diminishing returns.

Consider y → z with y outside B and z outside C. For x P y, every
d contributing to g(x) satisfies d P y by transitivity. Since d
is unmarked, coverage forces w(d) < w(z). Therefore g(x) < g(z)
and x precedes z in u. This is why moving just the marked labels
to the very front without respecting their predecessors would be
unsafe.

Now advance each y in W to immediately after its last strict
P-predecessor in u, or the beginning if none. Order movers in one
gap by u. Leave outsiders stationary. Even a moved label follows
all its predecessors at their old positions, so every mixture is
legal. In the all-moved order v each exchange above has y before z.

Scan v with C already contracted. Every outsider z outside C is
spanned by its fundamental partners in W, each already scanned
or in B. Thus all r(E) − r(C) picks are in W. Each also wins
without the contraction, again by diminishing returns. At most
r(C) members of W fail to win in v. This proves (1). For any
gain from u to v, keeping its old position can only add earlier
competitors relative to u, and taking its new position can only
remove them relative to v. This proves the switching claim.

## What can actually be measured?

Fix B publicly, for example empty. Propose x → z whenever there
is any qualifying middle y outside B. Use one left copy of each
label and one right copy of each outsider, putting the right copy
first on a tie. This simulates a strict order at unit cost per
comparison or less. An ordinary vertex cover of the violated
proposals gives A,K. Consequently

    |W − G| ≤ D + |B| + τ,

where τ is the minimum such cover size. By bipartite matching
duality a larger error than D + |B| forces at least the excess in
disjoint violated pairs on the two shores. Their middles can coincide.
[Pivot descent](../certificates/PIVOT_DESCENT.md) returns a valid
cover on every run of expected size at most (1+ε)τ using expected
O_ε(n) comparisons on each input. It need not reveal a matching.

We can also exploit rank. Write ρ(S) = r(B ∪ S) − r(B). Use the
[submodular version](SUBMODULAR_PIVOT.md) with cost

    F = |A ∩ W| + r(B) + ρ(A − W) + ρ(K).

The bits are retained left vertices and bought right vertices.
Complementation of *all* arguments of the left rank preserves
submodularity. Keeping the two ranks separate matters because the
two shores use opposite conventions. Each coordinate costs at most
one to change. There are at most 2n bits and matching size at most
n. Thus expected linear comparisons for fixed ε give a feasible
cover with expected F at most min F + εn. For each cover,

    |W − G| − D ≤ |A ∩ W| + r(C) ≤ F ≤ 2 (|A ∩ W| + r(C)).

This is an upper certificate. A high bill alone need not mean the
guess is poor.

**Sharp example.** Take r private pairs Xᵢ,Yᵢ of parallel labels
in direct sum. P orders X by increasing index and Y by decreasing
index with no cross relations. Scan all X first, and propose all Y
as W. Every possible winner set chooses X on a prefix and Y on the
rest, since Xⱼ before Yⱼ implies Xᵢ before Yᵢ for i < j. Thus no
two labels can switch independently (including mates), and D = 1
by swapping the adjacent boundary pair in a suitable interleaving.
For B empty the bad pairs Yᵢ₊₁ → Xᵢ give a matching of size r−1,
and removing Y₂ through Yᵣ covers everything. So r = D + τ even
for a feasible W.

## An exact interpretation using minors

Mark a set R of labels. Contract R ∩ W, delete R − W, restrict P
**after** transitive closure, and start from the restricted true
order. Then W − R is reachable in one independent batch exactly
when R meets every bad triple. Indeed surviving exchanges are
precisely the induced ones, by adjoining the contracted labels to
the exchanged basis. The surviving two-step inequalities are
therefore exactly the original ones avoiding R. Apply the
[fixed starting order test](BATCH_GRAPH.md).

Thus the minimum number of labels to remove is the transversal
number h of the bad triples on the original labels. The stronger
[reserve proof](RANK_BATCH.md) gives, for a minimum-cardinality R,

    |W − G| ≤ D + r(R) ≤ D + h.

Here D is measured on the original instance. There is no assumption
that D decreases under minors. The efficient two-shore test above
does **not** optimise over B. For example let one rank-one class have
winner y in W and m alternative outsiders z, and add m coloops x.
Learn just x P y for all x. Put all z before all x before y. Removing
y kills all triples, while the two-shore graph is complete m by m.

## Consequence for overlapping blocks

Use [the block model](../packets/BLOCK_COMPETITORS.md) with at most d
blocks per label, d ≥ 1, and p pieces with ordered chunks of size
at most a. P includes all earlier-to-later chunk comparisons within
each piece. Let e be the largest over all extensions of the least
membership error using one prefix per block, accepting a label when
it passes every incident cutoff. Then

    D ≤ pa + d(d+1)e.

Take the gains U of any batch. In each piece list its gains in chunk
order and assign each the gain a positions later as donor. Discard
as targets the last at most a per piece, keeping their donor service.
At least |U| − pa targets remain. Arcs to donors that are themselves
targets follow P and have outdegree at most d. Colour in reverse
order with d+1 colours. Keep the largest colour stationary and move
every other gain. This colour loses, yet in every incident block
each of its members precedes its winning donor. A correctly rejected
target needs an incident cutoff rejecting its donor too. Each donor
can pay at most d times by injectivity within a block. Wrongly
accepted targets pay for themselves. Thus the colour has size at
most de, as claimed.

Together these give an observable sufficient condition without the
hidden paths in the block argument. For example, expected linear
preparation with E[D + |B| + τ] ≤ c n for fixed c < 5/64 on every
required minor would imply exact expected linear comparisons by
[thinned repair](../repair/THINNED_SQUARE.md), since each missed
winner costs two membership bits. We have no general way to produce
such a P and W. The cover is useful for testing guesses, and the
sufficient condition itself needs no cover computation.

[Lean](../../LinearMatroid/BatchCover.lean) checks the preparation,
switching and residual count given fundamental support inequalities
and a sorted enumeration. The minor characterisation, algorithmic
bounds and block corollary here are written proofs.
[Small binary checks](../../scripts/check_batch_cover.py) enumerate
left covers and mixtures, including incompatible guesses and loops.
