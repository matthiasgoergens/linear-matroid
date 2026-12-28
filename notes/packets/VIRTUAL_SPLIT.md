# Pretend the separator is sorted

We can sometimes avoid [sorting a separator](../exchanges/SWAP_SHORE.md)
altogether. The price is in missed winners. The comparison algorithm
never asks for the separator order, even on a sample.

Fix a matroid M and any strict partial order Q. This order can be
invented. Partition the labels into unions of [possible-exchange
components](../exchanges/SWAP_COMPONENTS.md) computed under Q. Choose a public
discard set S, possibly empty.

**Theorem.** With no comparisons we can construct an ordinary matroid
on each remaining piece. Solve these problems on the **actual** keys
and take the union W of the winners. Let D be any set outside S such
that the true order respects Q on the complement of S ∪ D. Then

    |G − W| ≤ |S| + |D|,                |W| ≤ rank(M),

where G is the true minimum basis. Take the transitive closure of Q
**before** restricting it. The algorithm never needs D or its size.
True or false, every hypothetical comparison disappears before the
local solves. In particular they can use ordinary unrestricted solvers.

A sharper error count is often helpful. If the sum of the local
ranks is rank(M) − a, the number of wrong membership bits is at most

    2(|S| + |D|) − a.                                         (1)

There is no need to pad for a repair algorithm accepting arbitrary
masks. The union can be dependent. With rank-sized output required,
pad arbitrarily, preserving the miss bound.

## Applying this to a separator

Start from true comparisons P and let S be any vertex separator of
its possible-exchange graph. Pick a linear extension σ on S of the
induced P. Impose it and close transitively to get Q. By the
[separator lemma](../exchanges/SWAP_SHORE.md#proof), each new nontrivial component
attaches to just one old piece of G(P) − S. Apply the theorem discarding
S. This costs at most |S| misses if no new relations were introduced
among the remaining labels. The largest local size is at most the
largest old piece, however many separator labels attach there.

Here is an exact unweighted test for the existence of such a σ.
Let L be the complement of S. For s in S let A_s be its strict
predecessors in L and B_s its strict successors in L under P.
Start with P on S. For each distinct s,t add the constraint t before s
if there are a in A_s and b in B_t with a **not** strictly before b
in P, allowing a=b. The test is acyclicity.

Indeed if s precedes t we impose every comparison A_s before B_t.
Conversely any new comparison on L has a witnessing path using the
new order. Its first and last visits to S occur in σ order and the
exterior segments were already in P. Equal first and last visits
give nothing new. This proves both directions. A σ extending P on S
cannot create a cycle in P, by shortcutting all old paths between
separator labels. The same test on L − D works if we want to budget
a further public exception set, still using the original closed P.

For example all separators work in a poset of height at most two.
Put minimal separator elements first. Every separator element with
a predecessor has no successor, and can go in the second group.
More generally, for a fixed σ only the actual backwards comparisons
in the rectangles A_s × B_t for s before t need covering by D.
This charge can depend on the realised weights. No optimisation over
unknown weights is used to pick σ.

**Why the condition matters.** If aᵢ < sᵢ < bᵢ are disjoint triples
and the actual order puts whole triples in reverse σ order, imposing
σ creates aᵢ < bⱼ whenever i precedes j in σ. These include a
matching of |S|−1 violations on L by taking consecutive indices.
Checking just the generating comparisons would miss them all.

## The missing winners when D is empty

Use the ordinary component matroids for Q and then **delete S in
those matroids**. Deleting S first in M could introduce exchanges.
Let p be the actual order. Extend its restriction on L to a full
order q respecting Q. For instance, give each label the position of
the latest retained member of its inclusive Q-downset in p, default
zero, then break ties by a topological order of Q. Every retained
label gets its actual position. This is a proof witness only.

Every M winner in q outside S wins in its component matroid and
survives deletion of S by diminishing returns. The remaining order
inside the component is exactly the one used in the solve. Thus
every true winner outside S missing from W lost in q.

Use the [inversion matching](../exchanges/INVERSION_MATCH.md) between the two
answers of M. Match each such missed winner to a distinct winner
of q that loses in p. The pair reversed, so the partner must be
in S. These charges use only **actual losers** in S. The actual
winners in S charge themselves. This proves the bound, summed over
all pieces once. The component ranks before deletion sum to rank(M)
by evaluating any extension of Q. Deleting S cannot increase them.

## Hidden exceptions and a stability theorem

For two matroids M,N, possibly of different ranks, let

    d(p) = |G_M(p) − G_N(p)|.

If orders p and q agree after discarding h labels, then

    |d(p) − d(q)| ≤ h.                                         (2)

A short proof moves the h labels one at a time from q to p. Scan p
left to right, inserting each discarded label immediately after its
already placed predecessor, or first. The relative order of retained
and already placed labels stays correct. Moving one label earlier
can only add that particular winner in each matroid, displacing
one old winner if the answer changes. If both change, the shared
winner count gains the same new label and loses at most two old
ones. It therefore changes by at most one. Moving later reverses
the argument. Since d is rank(M) minus the shared count, (2) follows.
The constant is sharp even on disjoint pairs. Let M choose one per
pair, and N force the first designated label of each pair. Flip
the order in any h pairs starting from agreement.

Now N is the direct sum of the local matroids after deletion, with
loops on S. Find an order q agreeing with p outside D and satisfying
the restriction of Q to L, with no constraints on S. Such a lift
exists by the same downset construction. The previous argument gives
d(q) ≤ |S|. Inequality (2) gives d(p) ≤ |S|+|D|. In particular D
does not have to be deleted from the local problems. The two answers
can both move when D moves and we still pay only once.

This also extends [joint seeds](../exchanges/JOINT_SEEDS.md). Any upper bound
on directional disagreement over extensions of a proposed poset
increases by at most its deletion distance from the actual input.
Unlike [simulation of a promise solver](../repair/ORDER_REPAIR.md), no cover
search, set maxima or virtual key comparisons are required. Here
we need the stronger hypothesis that the proxy is a matroid that
we can solve on unrestricted keys.

## Use the bound recursively

We can design a tree of these reductions using only structural
computation after preparation. At each node choose a new hypothetical
order for the current ordinary matroid. The children inherit actual
weights. A child miss relative to its own optimum costs at most one
additional miss upstairs, by set inclusion. Thus with exact leaves,

    total misses ≤ Σ_nodes (|S_v| + |D_v|).

The public discards are disjoint. Even the hidden charges can sometimes
be pooled. If **one** order q agreeing with p off D respects every
node's retained constraints, run the whole error proof at q using
only public discards. The final proxy is a direct sum of leaf matroids
with loops elsewhere. Apply (2) once at the root. This costs only
|D| additional misses regardless of depth. Freeze the tree for this
argument, even if earlier comparisons selected it. Acyclicity and
the violation cover must now be checked on the transitive closure
of the **union** of the retained constraints.

For example, if on each arbitrary input an expected linear preparation
left such a tree with bounded leaf sizes and expected pooled charge
at most n/16, (1) and [thinned repair](../repair/THINNED_SQUARE.md) would give
expected linear exact optimisation. A single tree with charge k also
gives [single-prediction repair](../repair/SAMPLE_POTENTIAL.md) with at most
2k erroneous bits. We have no general preparation meeting this goal.

## Formal scope

[VirtualSplit.lean](../../LinearMatroid/VirtualSplit.lean) constructs the
lift witnesses, uses the component rank theorem, proves the deletion
bound for local greedy bits, and transfers any proxy promise through
hidden exceptions. [ProxyDistance.lean](../../LinearMatroid/ProxyDistance.lean)
proves (2) in one direction by two inversion matchings. If two routes
collide at one label, it was itself an old miss, so its old-miss
ticket and its discard ticket suffice. Swap orders for the reverse
inequality. The separator order test, direct-sum assembly and recursive
cost consequences above are written proofs.
