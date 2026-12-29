# Only marginal drops on legal prefixes count

[Projecting onto an exchange cover](../exchanges/PROJECTED_SHORE.md)
uses slack minimisation as the auxiliary comparison problem itself.

[A sorted chain is free](FREE_CHAIN.md). One can exclude any single
public chain from both n and D in the bound below.

Suppose our comparisons already rule out some orders. A marginal
might change thousands of times on subsets we can never visit. We can
ignore all those changes, even in recursive calls.

**Theorem (written proof).** Let P be a known poset on n ≥ 1 keys
and f a known real submodular function defined just on its ideals.
The hidden order extends P. For each x consider chains of ideals
avoiding x but containing all its strict predecessors. Let D ≥ 1
bound the number of strict drops of the x marginal on any such
chain, for every x. Put H = 1 + log* n. Exact greedy increments
take expected

    O(n H log₂(2HD) log₂(2D))

comparisons on every order. Unweighted work can be exponential.
This extends [signed jumps](SIGNED_JUMPS.md). For example the
downclosure extension of a modular function on a chain can give
the last key n−1 drops, even though its legal marginal is constant.

Two obstacles are worth separating. Forcing a cover by deletion and
contraction can evaluate illegal sets. Instead minimise slack over
the missing coordinates. Also, moving a good key to a public position
can violate precedence. Move its predecessors along with it.

## 1. The reference graph

Subtract f(∅). For any legal reference order with vector v put
s(I) = f(I) − v(I), using additive notation for vectors. This slack
is nonnegative by scanning I in reference order. Its zero ideals are
closed under union and intersection, and include the reference
prefixes. Draw **all** arcs x → y for distinct keys such that every
zero ideal containing y contains x. This transitive graph includes
P and goes forward in reference order. Its ideals are exactly the
zero ideals, by taking unions of least zero ideals.

Slice between nested zero ideals A ⊆ B by evaluating f(A ∪ I) − f(A)
on ideals in B−A. Its reference graph is induced. Indeed a set
I ⊆ B−A is a zero ideal of the slice precisely when A ∪ I is zero.
Legal chains lift by adjoining A, so the bound D survives.

Weak components are independent of the reference. A bipartition has
no arcs across it exactly when both sides are P-ideals and their
f values sum to the full value. Nonnegative slack proves this for
any reference. In that case f adds across the partition on all ideals:
for X in one side and Y in the other the nonnegative deficit
f(X)+f(Y)−f(X∪Y) is nondecreasing in each argument by submodularity
and zero at the two full sides. Here and below slices are normalised.

## 2. Project away a cover without evaluating illegal sets

Let K be k keys and W the rest. On ideals I of P restricted to W put

    h(I) = min {s(A) : A a P-ideal, A ∩ W = I}.

The downclosure of I is feasible. Union and intersection of minimisers
show submodularity. The zero ideals are the traces of zero ideals,
hence precisely the ideals of the reference graph induced on W.
The greatest minimiser exists by union and grows with I: for I ⊆ J
intersect the two minimisers for I and take their union for J.
Submodularity forces both to minimise, so the union cannot enlarge
the greatest minimiser for J.

**Projection lemma.** In any legal order π the greedy increments of
s on W differ from those of h in the restricted order at at most
(2D+1)k positions.

Follow greatest minimisers along the W prefixes. They form a nested
chain of ideals. Refine it into a legal order σ, including any
initial and trailing K keys. The W order is unchanged. At a step
where just the next W key enters, its increment equals the projected
increment. At most k steps add K keys too.

To compare π and σ, take the union of their two strict prefixes
before each W key. These ideals are nested and specify a third legal
interleaving with exactly those prefixes (fill each gap topologically).
From either order to this one every K key moves weakly earlier
relative to W. Fix the target prefix from left to right by sliding
the next desired key left over the intervening keys. No W key needs
to slide left, since the untouched suffix keeps its old order and
every K predecessor in that order is still required before it.
All swaps are legal. Each moving K key makes one slide. Its marginal
changes at most D times by the legal chain hypothesis. At other
swaps the opposite increment is unchanged since the two sum to a
fixed difference. Thus at most Dk W coordinates change on each
route. This proves the lemma. No drop bound on h is asserted.

## 3. From a crossing cover to prediction

Take ordered parts whose prefixes are zero at the reference. Suppose
K covers all crossing arcs not certified forward by comparisons.
For any compatible π let τ concatenate the parts, keeping their
internal π orders. This is legal since P is in the graph. We claim

    Hamming(Δπ f, Δτ f) ≤ (4D+3)k.

On W the projected h has exactly the surviving reference implications.
Its greedy vector is identical on the two restricted orders. To see
this, let A be the first remaining part, I any prefix of the current
order, X = I ∩ A, Y = I−A. The least zero ideal Z containing Y
avoids A−X because all crossing arcs are forward in the current
order, including transitive ones. Hence A ∩ Z = X ∩ Z is zero.
Submodularity gives h(X ∪ Z) ≤ h(X), and A ∪ Z is zero. The gain
of adjoining A on X ⊆ I ⊆ X ∪ Z is nonincreasing, so

    −h(X) ≥ h(A ∪ I) − h(I) ≥ −h(X ∪ Z) ≥ −h(X).

Thus h(I) = h(X) + h(A ∪ I). This splits the increments exactly
between the restriction and the contraction. Iterate on the latter
using the induced graph. This proves equality on W for h.
Apply the projection lemma twice, add back v, and charge K itself
once. The stated bound follows.

## 4. Generating a cheap cover

Use [combined passes](../repair/HYBRID_PASSES.md) through its
inequality (3) and public minimisation, with accuracy parameter
M = ⌈C D⌉ for an absolute constant C. Here are the details needed
to transfer that proof from grouped matroids.

Use the same size tests and trigger lists. Require every part prefix
and the prefix just before its final trigger to be P-ideals. Test
connectedness on the normalised slices as in Section 1. The hidden
split inserts keys in true order in the transitive reference graph
and closes an oversized component at the inserting trigger. There
are no arcs from a removed component to other present keys. Hence
the prefixes, including those just before triggers, are zero, and
the induced graph proves every size test. Conversely, any legal
tree lifts by concatenating leaf orders, putting triggers last and
combining independent components in public order. This gives a
legal reference, with every descendant graph induced.

The [forest description](../general/GROUP_FUTURE.md#2-two-descriptions-paid-once)
therefore applies with outgoing and incoming degrees. Use the
[drop code](DROP_CODE.md) on legal ideals for the lift and the sum
of all internal node functions pulled back by restriction to their
keys. This sum has O(HD) drops per key by the depth bound and
Section 1. Its greedy vector determines every summand's vector:
any legal order with that aggregate has zero total slack on every
prefix, so every summand is tight there. Thus both descriptions
still cost O(nc) bits with c = ⌈log₂(16HM)⌉. The first pass is
unchanged.

### Keeping the local replacement legal

Use the [slot convention and invariant](../general/KEY_FLOOD.md#why-the-plan-survives).
Propagate public lower slots along P by taking the maximum over
predecessors including the key. Slots remain valid. Break public
good ties topologically. Permanently mark the entire nonanchor run
immediately preceding each unsampled trigger, even outside its block,
and all triggers. This includes the old permanent marks and costs
the same expected O((1+l)s) for s triggers and anchor rate 1/l.

Use the gaps between successive triggers, with end gaps, numbered
from zero. The true gap of a nontrigger counts preceding triggers.
Assign a good x the gap counting dates sᵢ ≤ lo(x). It is no later
than its true gap: if x precedes an unsampled trigger of equal slot
it would be permanently marked. A sampled trigger has date strictly
above its slot. Assign each bad nontrigger its true gap provisionally.
Now lower each nontrigger's gap to the minimum provisional gap of
itself and all its nontrigger P-successors. Good gaps stay fixed by
monotonicity of good lower slots and the true-gap bound. A predecessor
of a trigger stays before it. A successor of trigger i stays after
it: every good descendant has lower slot at least sᵢ by the old
crossing invariant, since P is included and the trigger is last in
its block. Thus the gaps respect P. Inside each gap extend P keeping
the public good chain. This is possible since its order extends P
on those keys. Put the triggers between the gaps in the original
sequence. Bad nontriggers can only have moved to earlier gaps.

Every block member still precedes its own trigger (apart from the
trigger itself). Every old crossing head from block i still follows
trigger i: all its P-descendants outside the triggers are themselves
crossing heads from i by transitivity and the forward block order.
Thus the minimum used to lower gaps is still at least i (number
triggers starting at one).

For completeness process one block A at a time after contracting
earlier blocks. The new prefix through its trigger is A ∪ C with
no old arc from A into C. The old least zero ideal containing C
avoids A. Thus C is legal, and submodularity with that zero ideal
gives s(C) ≤ s(A ∪ C). Since s(A)=0 the same inequality
s(A)+s(C) ≤ s(A ∪ C) survives changing the modular term to the
new reference. Both sets are therefore zero in the new slack.
This proves saturation and excludes any new arc from A into C.
Hence new crossing heads still follow the trigger in the new order,
which for good heads means lo ≥ sᵢ and for bad heads implies true
precedence by the one-way gap movement. The induction continues in
the contraction. Component tests are intrinsic by Section 1.

The replacement vector given the bad mask now costs at most c bits
per bad key by the drop code conditional on the good chain. The
sparse forest into bad heads and the two tests use only the directed
graph and the restored invariant. Thus the local passes and public
price telescope give E F = O(n/M) total cover plus trigger count
in expected O(n H c log₂(2M)) comparisons. Public references are
legal greedy vectors saturating the split prefixes, with triggers
last within blocks. The search can enumerate all such orders.

## 5. Exact recovery

Refine the chosen blocks by isolating their last triggers, adding
them to the cover. Section 3 and the triangle inequality down the
tree give at most (4D+3)F wrong coordinates on **every** extension
of the transcript. Repeat the prediction until this is at most
n/(8·128²). Taking C large makes the expected trial count at most
two. Use [signed repair](SIGNED_JUMPS.md#3-from-two-filters-to-exact-repair)
with cap 128. Here is why its filter works on ideals.

* Use the strengthened comparison poset. Restricting the domain to
  its ideals preserves submodularity and only removes legal contexts.
  Shift by a modular term to make all legal increments nonnegative.
  The reverse problem uses complements of reverse ideals.
* Pass [piece constraints](SPARSE_PACKETS.md#why-the-sample-inherits-the-full-guarantee)
  to every recursive call. Unions of pieces in an ideal are ideals
  of the parent, as is seen by extending the ideal to a full list.
  For an available piece expand its members in fixed topological
  order. Each summand sees a legal chain, giving at most 128D drops.
  This applies also to the final frozen grouping.
* For the sampled vector use tight **ideals** of whole packets
  with the same precedence rule, summing piece answers. These are
  closed under intersection and union and contain every true sample
  prefix. The largest tight ideal avoiding forbidden columns therefore
  has exactly the background identities of the signed filter. The
  row sets T are ideals. In the gain of adjoining T to a growing
  ideal, add T in topological order. Each summand has at most D
  drops while absent and at most one more when already present.
  Thus the closure spanning cost and own-coin bounds are unchanged.

The same retries give expected child volume at most 23n/128 with
strict size decrease. After j generations the drop parameter is at
most 128^j D. Both logarithms in the cost grow by at most a factor
O(j+1), summable against geometric volume. This proves the theorem.

## Consequence for freezing

After any transcript that fixes some increments on every extension,
one may solve **only the remaining keys** with the original legal
drop bound. On a remaining ideal evaluate the original function on
its downclosure and subtract the fixed contributions there. Indeed
the result is the same on every ideal lifting it: add the missing
fixed keys in legal order. Thus it is submodular by lifting two
ideals and using their union and intersection. For a legal chain
before x take downclosures and adjoin the strict predecessors of x.
These are nested legal lifts, so the new marginal inherits D.
This removes all frozen keys for free in the comparison model.
It does not remove the need to solve sampled packets, whose keys
may still have unknown individual contributions.

In particular the [three-child sparse bound](TENT_REPAIR.md) now
holds with legal D throughout. Pilot pieces inherit the precedence
constraints and the proof of Section 5 applies to their filters.
The third child can simply use the induced function on J. Its size
is at most |J| and its drop bound at most D, within both old estimates.

## Verification boundary

[IdealDrops.lean](../../LinearMatroid/IdealDrops.lean) checks the
uncrossing and nesting implications given the lift optimality
inequalities, the projected prefix equality with a tight witness,
and the replacement slack inequality for integer costs. The
interleaving, graph, gap and comparison arguments are written proofs.
The [finite check](../../scripts/check_ideal_drops.py) uses 2,000
seeded eight-key instances with truncated modular sums defined only
on ideals. It checks projected equality on the surviving orders
(1,118 multiple removals) and 6,000 gap replacements starting from
consecutive blocks (1,792 graph changes). It does not simulate the
weighted populations or prove the asymptotic bound.
