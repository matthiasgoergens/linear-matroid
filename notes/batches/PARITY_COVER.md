# Choosing all three roles by binary equations

[The reserve bound](RANK_BATCH.md) lets us minimise the rank of the union of the three roles directly and pay it just once.

The [batch test](BATCH_COVER.md) proposes triples (x,y,z). The
active ones satisfy w(x) ≥ w(z). We want to hit them cheaply.
Removing a middle y can dispose of a large rectangle of violations.
Deciding which middles to remove in advance can be expensive.

Here is an expected linear comparison algorithm that optimises all
three choices together under a stronger covering condition. It works
for arbitrary public triples, with no promise about the hidden order.

## One bit, or several, at each label

Give each label a bit for each role. Require for every active triple

    a(x) ⊕ b(y) ⊕ c(z) = 1.                                    (1)

Selecting all middles works. An ordinary cover hitting an edge
twice may fail. To relax this restriction, give a label several
bits in each role and specify publicly **which bit each occurrence
uses**. Call each bit a port. Charge a label for a role just once
if any port in that role is on. We can even charge it just once
across all roles for the minor deletion problem. Distinct roles
remain distinct when x = z.

**Theorem.** Let R be the binary rank of the augmented equations of
the active triples. For n labels we can find the cheapest feasible
assignment using expected

    O(n log₂(2 + R/n))

weight comparisons on each input. This is linear with O(n) ports
or even O(n) ports used in the active triples. Neither R nor those
ports need be known. Any public cost function on assignments works.
No polynomial bound on structural computation is intended.

**Proof.** Represent each equation by a binary vector with ones at
its three ports and the final constant coordinate. The comparison
cell z before x contributes the whole public bundle of its vectors.
Include diagonal equations for free. Take the rank of the union
of the bundles modulo the diagonal span. This is an integer monotone
submodular function on cells by the dimension formula for subspaces.
Apply [active cell spanning](CELL_SPAN.md) to obtain true cells of
full rank. Their vectors together with the diagonals span all active
equations. The augmented assignment (bits,1) must be orthogonal to
them and this is sufficient. Optimise by free search.

For a proposed basis W take A,B,K from the three roles. We can
directly minimise

    |A ∩ W| + r(B ∪ (A − W) ∪ K).

The result plus the independent batch gain D bounds the misses.
The comparison call works unchanged for the cardinality of the
union or for a list of different costs chosen *after* the call.

## Precisely what the restriction costs

Given a set of labels S, allow only ports owned by S. Consider all
odd collections of active triples. In each collection cancel equal
ports in pairs and keep the labels of the remaining ports. Then

* S supports a solution of (1) exactly when it hits every such
  remaining label set.
* The original hitting problem imposes only the singleton collections.

Indeed a sum of an odd number of equations still has right side one.
Conversely an inconsistent binary system on the allowed coordinates
has a row combination giving 0 = 1, exactly such an odd collection.
Equivalently, it is enough to consider sums of the learned basis
equations. Thus we can exhibit the obstruction to *any* proposed
support after one comparison call.

Splitting ports can only help, since each child can copy its parent.
Giving every occurrence its own port recovers ordinary covering
exactly by selecting one hit per triple, but the rank can then be
as large as the number of active triples. One may instead partition
the triples into public groups and give each label one bit per
role per group. For example if in each group the active triples
form a Cartesian product, an ordinary cover contains one whole
active shore in that group. Select just that shore. This recovers
the exact minimum number of labels whenever the condition holds,
in linear expected comparisons if total active label incidences
over groups are linear. The algorithm need not recognise products.

## A binary separation and a repair with one extra bit

Take m ≥ 2 basis vectors yᵢ, outsiders zᵢ parallel to yᵢ, and an
outsider Z equal to the sum of all yᵢ over the binary field.
Add m+1 coloops x₁,…,xₘ,X. Propose the basis of all coloops and
all yᵢ. Learn that every coloop precedes every yᵢ. Use true order

    Z < all xᵢ < all zᵢ < X < all yᵢ.

At each yᵢ the active pairs of endpoints are

    (X,Z), (X,zᵢ), and (xⱼ,Z) for every j.

X and Z suffice, and two disjoint triples force two labels.
Yet with one bit per role, comparing equations forces a(xⱼ)=a(X)
for all j and c(zᵢ)=c(Z) for all i. Unless an entire endpoint
shore is bought, all m middles must be bought. The optimum is m.
Equivalently the three displayed triples with j=i sum to a constraint
on xᵢ,yᵢ,zᵢ, giving m disjoint obstructions.

Now split just the X port according to whether the outsider is Z.
Turn on X only away from Z and turn on Z everywhere. Every active
triple is hit once. This partition uses public structure alone.
X can be designated in advance and Z is the only outsider adjacent
to every yᵢ. No change to the graph or the objective is needed.

To see the simultaneous advantage over fixing any one role empty,
add a disjoint component with a single basis label y, m parallel
outsiders and m more coloops. Learn that these coloops precede y
and put the outsiders before them. Selecting y handles this complete
rectangle. The combined optimum is three with the extra bit. Forbid
the middle role and the new component costs at least m. Forbid X's
role and the first component has the m disjoint remaining pairs
(yᵢ,zᵢ). Forbid Z's role and it has (xᵢ,yᵢ). This separates the
cover objectives, without claiming a lower bound on finding a basis.

## What remains

The open step is to control the extra odd collections cheaply for
arbitrary preparations. A concrete target is to choose public port
splits in expected linear comparisons with E R = O(n) and expected
minimum rank bill plus D below cn for fixed c < 5/64 on every required
minor. Concavity pays for the random rank. [Thinned repair](../repair/THINNED_SQUARE.md)
then suffices. The binary example shows why bounding just singleton
collections for an unsplit representation would leave a gap.

[Lean](../../LinearMatroid/ParityCover.lean) verifies that a satisfied
equation hits its triple, spanning preserves every assignment, and
the obstruction alternative for affine Boolean rows on a specified
list of free coordinates. The comparison reduction uses the written
cell spanning theorem. [Exhaustive assignment checks](../../scripts/check_parity_cover.py)
compare full and compressed systems on small random families.
