# Selection with crossing quotas and a prefix guarantee

[Local exchange certificates](../ideals/INTERVAL_PRICES.md) let the same interval solves support a shared price for many rows.

Suppose someone hands us a list of sets with upper quotas. These
sets can cross arbitrarily. We know that the intended answer G
respects every quota. We have one more promise. For each prefix P
of the actual cheaper-first order, some quota (S,k) gives the exact
count

    |G ∩ P| = k + |P outside S|.                               (1)

All quotas give upper bounds, so the minimum gives the answer.
We never see the prefixes in advance. Use a strict order throughout.

**Theorem.** The unordered set G can be found deterministically in
O(n+B) comparisons, where

    B = sum over rows of min(|S|, n−|S|).

We can take this sum over **any subfamily** witnessing (1) for all
actual prefixes, picked in hindsight. We can even group its rows
around arbitrary reference sets C, taking instead

    B = 2 sum over groups [min(|C|, n−|C|) + sum in group |S △ C|].

The references need not be rows. For example any number of quotas
on half-sized sets differing from one common set in O(n) entries
altogether take linear comparisons. So do linearly many bounded
sets scattered over the ground set. The empty quota of zero and
the whole ground set with quota |G| cost nothing in the first bound.

This is a promise on **one answer and one order**. Arbitrary crossing
quotas alone do not give (1). An important application is to compile
overlapping matroid minors into rows, described below.

## A split that resolves labels on both sides

At equality every earlier label outside S wins and every later
label in S loses. Indeed the earlier winners in S must already
number k and all earlier labels outside must contribute.

The promise survives removing **any** labelled winners and losers
whose status is known. Intersect each row with the remaining set
and subtract the number of removed winners in it from its quota.
For any residual prefix take an original prefix inducing it.
A witnessing row still contains all the early losers and no later
winners, and all its remaining quota is filled by early winners.
This also works if some removed winners were interspersed with
the remaining labels.

1. Split the active labels into cheaper and dearer halves by
   deterministic linear selection. Find all rows minimising the
   right side of (1) for the cheaper half.
2. In the cheaper half keep unresolved only the labels in **every**
   minimising row. All others win. In the dearer half keep unresolved
   only labels outside **every** minimising row. All others lose.
3. Remove the decided labels and restrict the rows as above. Solve
   the remaining cheaper half first, using the rows intersected
   with that half and their current quotas. Then remove those newly
   decided labels, adjusting the quotas, and solve the dearer half.

In the first recursive call the later labels do not occur in any
of the queried prefixes. Intersecting with the earlier half without
decrementing the quotas thus preserves the promise there. Empty
instances end immediately and a singleton uses (1) directly.

## The bill

Consider any subfamily witnessing all prefixes. The same arguments
preserve its promise, so at each split some minimiser comes from
this family. Pick it only for the analysis. Let l,r be the unresolved
child sizes, s,t the two side sizes of this row in the active set.

    l ≤ s,  r ≤ t,  max(l,r) ≤ ceil(n/2).

Restricting any row to disjoint children never increases its total
smaller-side cost. The chosen row becomes full on the left and
empty on the right, so its entire cost disappears. Thus

    B_left + B_right + min(s,t) ≤ B.

For n ≥ 2, ceil(n/2) ≤ 2n/3. Therefore

    n + 3(l+B_left) + 3(r+B_right) ≤ 3(n+B).

Induction pays for every linear scan. The balanced halves also
give O(n log n), so take the smaller of these two bounds.

For the grouped version, restrict the centres too. If the chosen
row has distance d from its centre of smaller-side cost a, the
two restricted centres cost at most a in sum and at most d.
Indeed the left centre pays at most the missing labels on the left,
and the right centre at most the present ones on the right. Both
are mismatches with the chosen row. Drop that row from the group
in both children, charging it henceforth as an individual row
of zero cost. Its distance d disappears. The saving before doubling
is at least a+d−min(a,d), hence at least (a+d)/2. Since min(s,t)
is at most a+d, the same induction works. Previously dropped rows
stay constant on descendants and if chosen require zero saving.

## Compiling overlapping matroid minors

Let M be arbitrary. Supply intervals [I,J] of the subset lattice,
I contained in J. Solve each minor (M restricted to J)/I on J−I
in its true induced order. Let W be its local winners. Emit the row

    S = J − W,     k = r(I).

**Validity.** The greedy basis on J contains every global winner
in J by restriction. It also contains W, since contracting I made
each of their rank tests harder. These two contributions can
overlap, but G ∩ S and W are disjoint. Thus |G ∩ S| ≤ r(J)−|W| = k.

**Witness.** For a prefix P the row bound is

    r(I) + |P ∩ W| + |P outside J|
      = r(I ∪ (P ∩ J)) + |P outside J|.

For any I ⊆ F ⊆ J this is at most r(F)+|P outside F| by adding
the missing labels to F. So it is exact whenever F witnesses
the prefix rank. Covering all nonempty proper cyclic flats by
intervals therefore suffices, with the two endpoint rows added.
See the [rank identity](ANCHOR_CHAIN.md). For a particular input
only one witness per prefix has to be covered.

**Comparison bound.** Pay for all local solves, then use the theorem
above. A convenient weight-independent sufficient condition for
linear cost is uniformly linear local solvers and

    sum |J−I| + sum over groups min(|C|, n−|C|)
        + sum over intervals |I △ C_of_group| = O(n).

Indeed S differs from I in at most |J−I| positions. No chain,
laminarity or disjointness of the intervals is assumed. Even
singleton intervals [F,F] can be useful and require no local solve.
The centres may be chosen by exhaustive unweighted search.

This gives a different criterion from [one extra quota](../structure/ONE_CAP.md).
For example take disjoint triples, give each quota two and truncate
the entire matroid at rank three. With at least two triples the
nonempty proper cyclic flats are exactly the triples. Their
intersection is empty and they cover the ground set. Singleton
intervals already give a linear bill. That example is also laminar.

## Why the scan bill can grow linearly with B

An earlier version incorrectly claimed O(n log(2+B/n)) by starting
the induction after several levels. The remaining budget need
not decrease fast enough. Here is the counterexample from review.

Take g=2^h consecutive blocks of g labels each, n=g², with g−1
winners followed by one loser in each block. Include the two
endpoint rows. For each boundary after block c, 1 ≤ c < g,
take the dyadic node split there. Its row consists of all losers
through c plus all winners in the left child. Give it quota equal
to the number of included winners.

This row witnesses every prefix from that boundary through the
next block's winners. The empty row handles the first winners
and the full row handles the end. At each dyadic split this is
the unique minimising row. An earlier row misses the active loser
at the boundary and a later row still charges for a future winner,
including when that winner lies beyond the current call. Previously
solved blocks are all earlier. The split therefore retains both
halves intact for h levels. The winners contribute at most n/2
entries per level and the loser entries total O(g²), so B is
O(n log n), yet the scan bill is at least nh. This concerns the
specified median algorithm, not a lower bound for all solvers.

## Limits and checks

For arbitrary matroids we can always use all cyclic flats, but the
bill can be large. Even an actual chain of witnesses can have many
large well-separated sets. Explicitly supplied chains admit the
stronger [nested solver](DIRECT.md). The challenge is to pay little
when the useful chain is hidden among many alternatives.

[Lean](../../LinearMatroid/SparseQuotas.lean) verifies the split and
restriction arithmetic, the scan bound on abstract recursion trees,
the grouped charge and parts of the interval argument. The algorithm
and its reduction to these lemmas are given in prose. Run
`python3 -B scripts/check_sparse_quotas.py` for generated prefix certificates
and all orders of six small binary instances with overlapping
intervals. The checker uses sorting to simulate median selection.
