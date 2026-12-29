# An arbitrarily long sorted chain is free

[An unordered extension](../exchanges/FREE_SHORE.md) allows any set
without internal possible exchanges in place of the chain for matroids,
with an extra set extrema term.

A public sorted list can be much larger than the set of new keys.
Where do the new keys land? Locating even one among N entries can
take log N comparisons. Greedy increments can be cheaper.

**Theorem (written proof).** Let f be a known submodular function on
the ideals of a public poset P. The hidden strict order extends P.
Let C be any chain in P and let m ≥ 1 count the keys **outside C**.
Suppose each outside marginal drops strictly at most D ≥ 1 times
along any nested sequence of legal contexts (ideals at which the
key is available). Put H = 1 + log* m. Finding all increments costs

    O(m H log₂(2HD) log₂(2D))

expected comparisons on each input. Both the length of C and the
drop counts of its members disappear. At m = 0 evaluate directly.
As usual, other computation is free. In particular the theorem
applies to a matroid with any number of already sorted elements
and even to grouped ranks with unbounded multiplicities on C.

The [drop code](DROP_CODE.md) omits a chain from a description.
Here we omit it from the comparison bound. We first learn enough
to freeze C after moving a few outside keys. Then we repair the
result using samples that always contain C.

## 1. A certificate for one end of an interval

Use the [transitive reference graph](IDEAL_DROPS.md#1-the-reference-graph)
of a legal greedy vector v. An arc i → j means that every ideal
tight at v containing j also contains i. This includes all of P.
Write s for the nonnegative slack after subtracting v and normalising.

At any legal context A for z, if A avoids every outgoing neighbour
of z, then f_z(A) ≥ v_z. Indeed A lies inside the greatest tight
ideal Z avoiding z. Apply submodularity of s to A+z and Z. Their
intersection is A and s(Z)=0. Dually if A contains all incoming
neighbours, f_z(A) ≤ v_z by using the least tight ideal containing z.

Thus for each outside key x, a single test against its **last incoming
chain neighbour** protects the lower bounds of all chain members.
The reverse test against its first outgoing chain neighbour protects
upper bounds. Either test may be blank. We can use different vectors
for the two directions if they agree on C.

## 2. Reduce the number of exceptions

Keep public lower and upper bounds on each outside key's true gap
(number of earlier chain members), closed under P. Analyse a hidden
set of bad keys, initially all m. We maintain two legal reference
orders. Both give the true increments on C. In the early order all
outside gaps are at most their true gaps. Every good key is at its
public lower gap. In particular, every outgoing arc from C to a good
key is already certified. Reverse the inequalities for the late
order and use upper gaps. Initially use the truth twice.

During a pass test the two forecasts of Section 1 on bad keys, using
the early graph for lower bounds and the late graph for upper bounds.
Both predictions are true by the direction of the displacement.
A bad key becomes good if both tests are certified, including blanks.
Keep all previous certifications.

**Updating the early order.** Give good keys their new public lower
gaps and remaining bad keys their true gaps provisionally. Replace
each outside gap by the minimum provisional gap over the key and its
outside P-successors. Good gaps stay fixed by propagation of the
public bounds. All gaps obey P, including constraints with C, and
are at most the true gaps. Within each gap use a fixed public linear
extension of P. Thus the relative order of C and all good keys
together is public given the bad mask.

For any arc z → x of the old early graph from C to an outside key,
the provisional gap of x still follows z. For good keys this was
certified, and for bad keys it holds in truth. Every P-successor of
x has the same obligation by transitivity, so taking minima preserves
it. Section 1 gives the old chain increments as lower bounds on the
new ones. Conversely, the context of each z contains its entire true
context, so diminishing returns gives the opposite bounds. For the
late order use the reversed poset and function f(E−A)−f(E), which
negates the reversed increments. This establishes the invariant.

**Implementing the passes.** Set c = ⌈log₂(2²² D)⌉ and b = 2^c.
Each fresh population guesses a bad mask with independent probability
1/b per key. Given a mask of size v the two reference vectors cost
at most 2cv bits by the drop code with the two public chains just
described. Impose each chain on P separately. Each resulting legal
chain of contexts was legal in P. Malformed guesses give blanks.

For each outside key and each direction run 32c+c+2
[weighted median probes](../prices/CHAIN_PROBE.md#the-row-lemma)
against C. Give 2^(32c) extra copies to guesses whose test remains
unresolved. Population mass grows by a factor at most 1+1/(4b)
per row. Fix the public bounds used for decoding throughout a pass.
If w bad keys survive, the true guess gained at least 32cw bits.
The mask costs at most cv+2m/b bits. Including population growth,

    32cw ≤ 3cv + 4m/b,          4w ≤ v + m/b.

After ⌈log₄ b⌉ passes at most 2m/b bad keys remain. Total cost is
O(m log₂²(2D)). Neither the mask nor the references need be learned.

## 3. Move exceptions, freeze the chain, predict

Let R be the resulting public transcript including P. Search for
K of at most 2m/b outside keys and an auxiliary poset Q extending
**P** such that

* on W = E−K every Q precedence follows from R, and
* all Q extensions give the same increments on C.

This finite search always succeeds. Take the hidden final bad set
and add to P the early arcs from C and late arcs into C, closing
transitively. Each added arc holds in truth. The second property
follows from Section 1. For the first, consider a path with endpoints
in W. If it visits C, between its first and last chain vertices use
the chain order. Up to the first visit it uses P and possibly a final
late arc, hence is certified by transitivity of the late graph and
the good endpoint's gap. The suffix is symmetric. Paths avoiding
C use only P. This argument needs no joint reference graph.

Keep the true W order and place each member of K just before its
earliest Q-successor in W or at the end if absent. Use topological
ties. This is a Q extension since successors of a successor are
successors. Finding those positions costs expected O(m) comparisons:
one set minima batch on outside keys, plus at most one comparison
per row with its first chain option. The resulting order is simulated
by owner keys and public ties.

[Freeze C](IDEAL_DROPS.md#consequence-for-freezing) on Q. Solve
the induced m-key problem using the legal-drop theorem, with the
simulated order as input. Its drop bound is still D. Restore the
known chain increments. This gives a prediction y for the original
order. These simulated decisions impose no Q assumptions on truth.

On every extension of the final transcript the simulated vector is
unchanged, by replay. The two P orders agree on W. By the
[interleaving argument](IDEAL_DROPS.md#2-project-away-a-cover-without-evaluating-illegal-sets)
at most 2D|K| coordinates on W change: slide each displaced key
left once from each order to a common interleaving. Thus

    Hamming(y, truth) ≤ (2D+1)|K| ≤ m/(8·128²).

We use only the bound on outside errors below.

## 4. Repair with the chain present in every sample

Use the [signed filters](SIGNED_JUMPS.md#1-test-one-key-inside-a-packet)
on the strengthened public order. Sample each outside key at rate
1/128 and always include C. Test **only outside centres** x. The
own-coin identities on those centres give expected marks at most
128 times the outside error bound in each direction. Also

    E Σ_{x outside} |↓x − Aₓ| ≤ 128m,

since Aₓ, the downclosure of earlier sampled keys, already includes
every chain predecessor of x. The sampled missing packets are
disjoint and contain only outside keys for those centres.

Assign each covered key to its earliest sampled successor allowing
itself. Chain keys own themselves. As in Section 3, only O(m)
expected comparisons are needed. Split packets into pieces of size
at most 128, passing the [inherited constraints](SPARSE_PACKETS.md#why-the-sample-inherits-the-full-guarantee).
All pieces whose owners are in C form a public chain: order them by
owner and then by piece, adding these valid constraints explicitly.
Every other piece contains only outside keys and has at most 128D
legal drops. Recurse with at most |sample outside| + m/128 outside
keys. Sum piece increments to obtain the sampled vector.

### Evaluating rows with arbitrarily many sorted columns

Use the two monotone submodular rows per outside x from
[signed jumps](SIGNED_JUMPS.md#2-learn-every-u-without-sorting-the-sample),
using tight ideals as in [legal repair](IDEAL_DROPS.md#5-exact-recovery).
Their difference tests the upper marginal. The row argument needs
only chains of subsets of true later columns. On any such chain the
backgrounds contain Aₓ, so no chain predecessor in the row's added
ideal can contribute. Each row therefore has at most

    (D+1) |↓x − Aₓ|

strict increases along that chain.

First span the true later **outside** columns with the zero-gain
closure, ignoring C. This costs expected O(m log₂(2D)) by
[one-sided closure spanning](CLOSURE_SPAN.md#first-solve-the-one-sided-problem)
and the preceding expectation. Adding any chain suffix to the
returned span gives the same value as adding it to the whole true
outside set by diminishing returns.

Now tabulate, for free, the value after adjoining successive suffixes
of C starting with the empty suffix. Keep just the locations of
strict increases. Find how many of these locations belong to the
true later suffix by exponential search from the empty end and
binary search in the last interval. Each test compares x with one
chain member. If j increases are reached, this costs O(log₂(2+j))
regardless of how many increases follow. The displayed bound applies
to j since all visited increases up to the true answer are on true
subsets. Jensen's inequality gives expected O(m log₂(2D)) in total.
The search need not locate x within a plateau.

### Finishing the recursion

Use the [same retry rule](SIGNED_JUMPS.md#3-from-two-filters-to-exact-repair)
on outside sizes only. Reject before recursing if more than 4m/128
outside keys were sampled, and retry if marks exceed m/128. Each
trial fails with probability at most 1/4+1/8. The two filters
certify every unmarked outside increment on all extensions of the
transcript. Remove these fixed keys for free, retaining C. Recurse
on at most 2m/128 outside keys with unchanged D. At zero outside
keys the remaining order is known, so all chain increments are
recovered even if they were never forecast correctly.

Every child is strictly smaller in outside size and expected total
child size is at most 18m/128 (two times 5m/128 divided by 5/8,
plus 2m/128). In generation i the drop parameter is at most 128^i D.
The two logarithms in the per-key cost grow by a factor O((1+i)²)
together. Summing against geometric volume proves the theorem.

## Consequences and checks

One can sort any h exceptional keys first and add O(h log₂(2h))
comparisons. All other legal drops can be measured **after** that
sort. For example a matroid on m ordinary labels may also have an
arbitrarily long sorted sequence of batches, with no bound on the
number of occurrences per batch. If ordinary labels occur once,
the comparison bound is the ordinary m-key rate. Even m=1 needs
only one comparison in this example by the drop code. Nothing here
gives a cheap way to sort a large fraction of arbitrary input keys.

[FreeChain.lean](../../LinearMatroid/FreeChain.lean) checks both
slack inequalities for integer values, propagation of a required
date and the shrink arithmetic. The [finite check](../../scripts/check_free_chain.py)
uses 1,000 seeded instances, 6,000 updated references, 44,885 legal
chain contexts and 3,000 lifts. The two graphs differed in 1,735
rounds. It exercises intermediate masks, not the comparison
populations or sampling bound. The algorithm has a written proof.
