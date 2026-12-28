# Replacing a batch of overlapping projections by one solve

A safe projection Q is a quotient of M on the same labels. Every
rank increase in Q is a rank increase in M at the same set. Thus
the cheap-first greedy answer of Q certifies winners in M. A
projection of the dual in reverse order certifies losers. Its
**support** is the set of nonloops. A label may belong to many
supports. Count each label just once in the union of the answers.

Fix any recognisable projection family closed under minors, direct
sums and adding loops. Think of laminar matroids, or even partition
matroids. All searches over unweighted objects are free.

**Exact, one direction.** If a fixed list of safe projections of
total rank O(n) certifies Ω(n) distinct winners on **every** order,
one safe projection from the same family has rank Ω(n).

**Allowing errors, either direction.** Suppose a fixed list in both
directions of total rank O(n) certifies Ω(n) distinct labels **on
average on a uniform random order**. There is one orientation N
of M, a set H and one family projection Q of N restricted to E−H
with

    rank(Q) − 95 |H| = Ω(n).

All three can be chosen without weight comparisons. Solve Q on
the actual input. At most |H| of its predictions can be wrong on
**any** order. For laminar projections the prediction costs at
most 35n comparisons deterministically by the [Lean solver](../heaps/DIRECT.md).
The constants in the progress guarantee can be very small.

Consequently the second hypothesis on every member of a minor-closed
class suffices for exact expected linear comparisons by
[noisy prediction](../certificates/NOISY.md). The first hypothesis gives deterministic
linear comparisons by peeling when the family solver is deterministic
linear. Closure of the input class under duality is unnecessary.
A random list independent of the input also works in the average
statement if its total rank is bounded on each draw, by averaging
over lists. One may also impose the average hypothesis just on
two-base inputs for the unrestricted problem, using the padding
and density reduction in NOISY.

Unlike the [repeated-key algorithm](../batches/LABEL_LAMINAR.md) we never
compute the entire table of answers. The proof uses only an
ordinary family solver. The [binary obstruction](BRANCH_BARRIER.md)
rules out the fixed laminar list hypothesis in general. Section 5
allows a different list in every weight interval, chosen in hindsight.

## 1. Two operations on safe projections

Contract any labels in Q and restore them as loops. The resulting
projection is still safe on the original M. Indeed a surviving jump
over X with the contractions present in Q is a jump over the enlarged
set in M, hence a jump over X. Different projections can contract
different labels. Deleting labels instead is safe when we delete
the same labels in M.

Projections with pairwise disjoint supports combine into one safe
direct sum. At a nonloop the marginal is exactly that of its own
projection on the full predecessor set. There is no interaction
to check between different summands.

## 2. Exact compression when all orders are covered

Let R be the sum of ranks and t > 0 the guaranteed distinct count.
Then **every set spanning all projections has size at least t**,
by putting it first. Conversely every union of greedy answers
spans them all, so this test is exact.

Set D = ceil(4R/t). We construct disjoint supports. Suppose S is
the union of those already chosen, with |S| < t/2. Contract S in
every original projection. While a label is a nonloop in more than
D remaining projections, contract it in all of them. This costs no
comparisons. At most R/D ≤ t/4 additional labels are contracted,
since every such step drops the sum of ranks by at least D.

The remaining ranks sum to at least t/4. Indeed S, the additional
contractions, and one basis of each remaining projection together
span every original projection. The remaining supports sum to at
most Dn. Choose a nonempty support of rank at least t/(4Dn)
times its size. Add this projected summand and its support to S.
Start the next iteration with the original list and the enlarged S.

At termination the direct sum has rank at least

    t² / (8Dn).

This is linear for R = O(n) and t = Ω(n). In this direction linear
coverage by overlapping projections of linear total rank and linear
rank in a single projection are equivalent. Running the same proof
on mixed lists would incorrectly put the same spanning set first
and last in the order.

## 3. A sparse list can be split even without a common order

Consider just one orientation. Suppose row i has support Uᵢ and
we can assign it an independent set Iᵢ in that projection, with
all Iᵢ disjoint. These assignments need not be greedy answers
under any common order. Write

    m = Σ |Iᵢ| > 0,    L = Σ |Uᵢ|,    e = L − |⋃ Uᵢ|.

We obtain one projection on a deletion with score at least

    m / 2^h,       h = 1 + ceil(192e/m).                         (1)

At a node consisting of a sublist let a count the assigned labels
and b count labels shared by at least two rows in the sublist.
Delete exactly those b labels, leaving disjoint supports. Each
remaining assigned set is independent and at most b assignments
were lost in total. Thus the direct sum has rank at least a−b.
It is safe on the common deletion. When the deleted labels return,
old winners outside the deletion stay winners in the restriction,
and restriction rank cannot exceed full rank. Hence at most b local
winners are false positives. Our guaranteed score is at least a−96b.

To find a good node, draw one edge for each shared label between
any two of its rows. Split the rows into two parts cutting at least
half the edges. Such a cut exists by averaging fair independent
colours, and can be found by free search. Each label now present
on both sides loses one unit of excess multiplicity. At a label
with u and v occurrences in the two children this is the identity

    (u−1)₊ + (v−1)₊ + [u,v both positive] = (u+v−1)₊.

Consequently the sum of b over all internal nodes is at most 2e.
The sum of a is m at every depth. Across h levels some node must
score at least (hm−192e)/(2^h−1), proving (1). Empty nodes are
allowed. Deletions are hypothetical tests on individual sublists,
never accumulated down the tree.

This is the point of counting labels **once** in each deletion.
A shared blocker can account for thousands of memberships, but it
can displace only one globally predicted winner when restored.

## 4. Getting sparse supports from just the average union

Pick the direction with larger expected coverage under a uniform
order, reversing the order in the dual. Write t for this expectation,
R for the rank sum in that direction, and b = floor(t/2).
Take the first b labels P of a uniform permutation and contract P
in every projection, extending with loops. In the remaining scan
the distinct greedy winners are exactly the original union outside
P. Assign each to one row where it wins. This gives E m ≥ t−b.

For a fixed rank-r projection its expected remaining support is at
most (n−b)r/(b+1). Indeed the next label is uniform on the remaining
labels. Its probability of raising rank is at most r/(b+1) by
conditioning instead on the first b+1 labels as a set. At most r
labels are essential there. Summing the support bounds gives

    E L ≤ (n−b) R / (b+1).

Some permutation with m ≥ t/4 has L/m ≤ 8nR/t². To see this when
R > 0, maximise m − t² L/(8nR). Its mean is at least t/4.
Find that permutation by unweighted search, then use Section 3.
This proves the random-to-worst-order claim. No concentration and
no independence between the projection answers are needed.

It matters that the list is fixed. If we had access to the true
basis we could always choose its fundamental cocircuits as rank-one
rows, each nominating a different winner. A random order used to
analyse such rows is no longer independent of them.

## 5. A hindsight criterion using independent assignments

Here is a way to bypass the fixed-list requirement in the comparison
algorithm. Fix constants k,C,δ > 0 with k integral. Suppose on every
order we can exhibit at most k disjoint intervals with the following
property. Use the ordinary slices (contract earlier labels and
restrict to the interval). On each slice give any safe projections
in either polarity, with disjoint independent assignments as in
Section 3. Across the intervals require at least δn assignments and
total support length at most Cn. The intervals, orientations, rows
and assignments can all depend on the entire order.

**These hypotheses suffice for expected linear comparisons** if the
family has a linear comparison solver and the hypothesis holds on all
members of the minor-closed input class, apart from bounded sizes.
One can alternatively require fixed lists *within* the chosen slices
with linear total rank and linear sum of average coverages under
fresh uniform interval orders. For that version take one interval
with linear average and apply Section 4. The fresh uniform orders
are independent of the hindsight choice.

For the assignment version take the best interval and polarity.
It has m ≥ δn/(2k) and L ≤ Cn. Section 3 supplies on this interval
a family projection on a deletion H with guaranteed score at least
γn, for a fixed γ > 0. For the average version use the corresponding
constant from Section 4.

Reveal a constant number of consecutive buckets by multiselection
so that shrinking any interval to whole buckets loses at most γn/2
labels, as in [critical cuts](../sampling/CRITICAL_CUT.md#4-even-hindsight-interval-choices-have-a-budget).
Let J be the shrunken interval. In the chosen polarity contract in
the projection the lost initial labels outside H, and delete the
lost final labels outside H. Treat H as loops for this construction.
The new projection-like matroid on J has lost at most γn/2 in rank.

There is a subtlety if some lost initial labels were in H. We need
only the following **test**, with no quotient requirement on J.
For every internal order of J the new row's winners include at most
|H| mistakes against the oriented J-slice optimum. Indeed extend
that order in the old interval by putting the trimmed ends back on
their respective sides in any order. Both greedy scans on J are
then exactly the corresponding parts of the old scans. The old
mistake guarantee applies, since it held for every order. Thus the
new row still scores at least γn/2 on every internal order.

Find such a row by enumerating aligned intervals, polarities and
family members and testing every internal order for the worst
mistake count. Earlier whole buckets determine the slice without
any further comparisons. Also require in this test that
every output be independent in the global orientation. This costs
no comparisons and the witness passes because the old projection is safe
on a deletion of a slice, so every set it selects is independent
there and hence in the oriented original matroid. Restricting to
the selected labels of J preserves that fact. Solve the chosen row.
Use [noisy prediction](../certificates/NOISY.md) on the resulting independent set.

This last reduction is a sufficient condition. We have no proof
that the required assignments exist on arbitrary matroids.

[A binary obstruction](INTERVAL_BARRIER.md) rules out both
hindsight criteria for laminar projections on general matroids.
The same examples admit a cheap noisy partition prediction.

## Verification

[ProjectionSplit.lean](../../LinearMatroid/ProjectionSplit.lean) proves the
half-cut existence for a multigraph, the duplicate identity, the
tree accounting, contraction safety and numerical bounds. The
[restoration bound](../../LinearMatroid/Noisy.lean) is
`Noisy.suspended`. The constructions of the lists and their
matroids, the uniform prefix calculation and the interval argument
are written proofs.
