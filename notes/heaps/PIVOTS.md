# When does random pivoting take linear comparisons?

These results follow up the randomised solver investigated on the
separate randomised branch. Everything here concerns upper quotas,
with a strict priority order after tie breaking. All bounds count
weight comparisons.

[Lazy pivot buffers](../pivots/LAZY_PIVOTS.md) give an instance-sensitive
bound for every matroid and at most 4n expected comparisons for
uniform input orders on a fixed matroid.

## Four credits per incidence

Let I be the sum of the sizes of the quota supports. Equivalently,
charge each element once for every quota on its path to the root.
A forest of depth h has I ≤ nh when depth counts quota nodes.

**Theorem.** Uniform random pivoting takes at most 4I comparisons
in expectation on every fixed input. In particular the algorithm
is linear for bounded depth, even with unbounded branching. It is
enough that the *average* number of quotas per element is bounded.

Here is the precise variant. Work bottom up, computing each node's
available size as its local population plus the sum of child ranks.
Its rank is the smaller of its quota and its available size. Erase
every quota at least as large as its available size. Such a constraint
is redundant by the bounds from below. Delete loops under zero
quotas and accept elements outside every remaining constraint.
Solve the remaining maximal supports as separate components.

In a component of size s pick one uniformly random element and spend
s−1 comparisons to put the pivot and all heavier items in H, all
strictly lighter items in L. Solve H first and deduct its winners
from all capacities before solving L. This is greedy in two consecutive
ranges. If L is empty remove the pivot before recurring. This is safe
because the binding root has more available elements than places.
A maximum independent set below it can omit any one specified item
when truncated to the root quota. In particular greedy rejects the
lightest item.

**Why the root pays.** Let t = |L|. After normalising both recursive
calls, the current root quota survives on at most one side.

* If the heavy winners fill the root, L consists of loops.
* Otherwise the root was slack on H and is erased there.
* For t = 0 there is only the smaller heavy call.

The root therefore loses at least min(t,s−t) incidences. Every other
quota may be copied to both sides, but its two supports are disjoint
subsets of the old support. Normalisation never increases this sum.
This counts original quota identities even if two residual supports
happen to coincide.

Now t is uniform on 0 through s−1. The sum of the guaranteed losses
is floor(s²/4), by adding the two sides of the triangle. Thus four
times the expected decrease in I is at least s−1. Induct on the
component size, adding the resulting bounds over the disjoint
recursive calls. No independence between their costs is needed.
One can start counting I after the initial normalisation.

[PivotDepth.lean](../../LinearMatroid/PivotDepth.lean) proves the local loss
inequality and the summed budget over all pivot ranks, with denominators
cleared. The root survival argument and recursive application to the
solver above are written proofs. The solver needs conditionally
uniform choices. A fixed reproducibility seed alone provides no
worst-input expectation guarantee.

## Staircases and several pivots

For growing sample sizes see [sorting a small sample](LOCAL_PIVOTS.md).
It gives a lower bound for identifying all gaps and a local alternative
that leaves most gap indices unknown.

Let level i contain two items, both heavier than either item at
level i+1. Prefix i has quota i. There are m levels and n = 2m items.
Consider algorithms that cut the priority order at up to p pivots,
recurse separately on the intervening ranges after contracting all
earlier winners, and use only the normalisation above between cuts.
Allow each pivot to become a singleton or join a neighbouring range.
Require a **fresh charge** of at least s−1 comparisons per nontrivial
component of size s. Direct partition scans qualify.

**Proposition.** For every fixed positive p the cost is Ω(n log n)
on this input, even with perfect pivot choices under this charging rule.

After a cut, any level split across ranges contains a pivot. So at most
p levels are lost. Within a range each intact level contributes one
winner. More explicitly, contracting complete earlier levels subtracts
one place per level. An initial orphaned lighter item is a loop because
its heavier partner used its place. A trailing orphaned heavier item is
free after the preceding capacities are enforced. The remaining complete
levels form a single smaller staircase. The same argument applies if a
pivot is settled separately. There are at most p+1 nontrivial children.

Before round r (starting at zero), at most
p times the sum of (p+1)^j for 0 ≤ j < r levels have been lost,
which is (p+1)^r−1. For every r with (p+1)^r ≤ m/2, at least m/2
levels remain. Each active component of a levels pays 2a−1 ≥ a.
Summing these rounds gives the claim. Variable p gives the analogous
round count, with a separate first-round charge when m is small.

**Why the charge matters.** The comparison graph must connect a
component to determine a full pivot partition from scratch. It need
not acquire s−1 *new* edges if old information is available. For
example, compare within every pair and verify that the lighter member
of each pair beats the heavier member of the next. These n−1 tests
either certify the whole staircase order or fail, in which case one
can fall back to a general solver. On the staircase all subsequent
pivot partitions are free. A lower bound for arbitrary pivot selection
with comparison reuse therefore cannot follow from this input alone.

## Balanced trees make the depth dependence tight

**Theorem.** For n ≥ 2 and h ≥ 1, the worst expected number of
comparisons of the uniform single-pivot solver above on forests
of depth at most h is

    Θ(n min(h, log₂ n)).

In particular O(n log(1+h)) fails even on balanced binary trees.
This is a restriction on how we partition components. The elementary
[offline algorithm](DIRECT.md) still uses at most 35n comparisons.

**Construction.** Take a complete binary tree with h levels of quota
nodes. Give every node two private labels. In decreasing priority
order traverse the left subtree, the right subtree, then the two
private labels. A node's capacity is the number of nodes in its
subtree, equivalently the sum of its children's capacities plus one.
The size of a height-j subtree is s_j = 2(2^j−1).

Each quota binds by exactly one label. Greedy takes the heavier
private label at each node. Both children fill their capacities and
the parent has room for exactly one more. Every ancestor has room for
the whole selected subtree since even the sum of its children's
capacities is strictly below its own. Swapping the priorities of any
private pair exchanges its winner, without affecting other winners.

**First pivot inside a subtree.** Until the first pivot in a given
subtree, its whole support stays together in one component.

* Initially every node binds and has positive capacity. An outside
  pivot sends the entire support to one side because it is an interval
  of the priority order. Removing a lightest outside pivot also leaves
  it intact. Contracting outside winners cannot change any capacity
  inside the subtree.
* No ancestor that is still present can become a zero quota above the
  untouched subtree. Deductions come from earlier ranges, hence only
  from preceding sibling subtrees along the ancestor path. All private
  labels of ancestors occur later. Winners already deducted form part
  of a globally independent set by greedy correctness. Their number
  is at most the sum of those sibling capacities, leaving at least
  the intact subtree's capacity plus one per intervening parent.
* Thus normalisation cannot delete the support as loops. Its own
  quotas still bind by the unchanged bottom-up computation. Erasing
  any slack ancestors leaves the support together under its own root
  or a higher kept node. None of its labels becomes unconstrained.

The recursion terminates with no undecided components, so every
subtree must eventually have a first pivot. This argument assumes the
stated normalisation and recursion, without an early fallback.

**A deterministic charge.** Bill the size of each subtree to the scan
containing its first pivot. Several bills can land on one scan, but
they all contain the same pivot. They are therefore nested. If the
scan has width s, the largest bill is at most s. Below a bill of size
r, the next is at most (r−2)/2. The sum is at most 2(s−1), by induction
starting with a leaf of size two. The scan costs s−1 comparisons.

Writing I for the sum of all subtree sizes and n = s_h, the two
children give I_h = n + 2 I_{h−1} with I_0 = 0. Hence

    2C ≥ I = h(n+2) − n,

where C counts weight comparisons in the scans. In particular even an oracle that tells us the
best pivot cannot avoid Ω(nh) comparisons if we scan every time.
For h = 1 the bound gives exactly n/2 comparisons.

**All sizes.** Use height j = min(h, floor(log₂(n/2+1))) and as
many disjoint copies as fit. They cover at least half the labels.
Any remainder can be free. Since j is of order min(h,log n), the
lower bound follows, including j = 1.

For the upper bound combine the incidence estimate with the usual
random splitting argument. Follow a fixed label. At every scan of
size s ≥ 2, with conditional probability at least 1/4 the number
of strictly lighter labels is between s/4 and 3s/4 inclusive. If
the label survives, its next component then has size at most 3s/4.
All other steps decrease size too. The expected wait for each such
shrink or termination is at most four scans by a geometric tail bound.
After O(log n) shrinks the label is finished. Sum over labels, charging
at most one comparison per participating label per scan.

**Several pivots.** If up to p pivots partition a component into
consecutive ranges and singleton pivots, every untouched support
still goes wholesale to one range unless hit. In one width-s scan
the newly hit supports form at most p descending chains. Group
these supports by distance d below their respective largest newly
hit supports. Each group totals at most s by disjointness, and at
most ps/2^d since at most p supports occur at that distance. Sum
the first ceil(log₂ p) levels and the geometric tail. This gives
at most s(ceil(log₂ p)+2) per scan and a lower bound of
Ω(I/log(1+p)) whenever a fresh scan costs at least s−1 comparisons.
The comparison reuse caveat from the staircase still applies.

### What has been checked

[PivotTree.lean](../../LinearMatroid/PivotTree.lean) verifies the rank
recurrence, exact support sum, and single-pivot lower bound given a
list of scans with nested bills covering the supports once. The
first-pivot argument establishing these hypotheses for the algorithm,
the expectation estimates and the multiple-pivot extension are written
proofs.

[scripts/check_pivot_tree.py](../../scripts/check_pivot_tree.py) instruments the standalone
[reference pivot solver](../../scripts/pivot_scan.py). Run `python3 -B scripts/check_pivot_tree.py`. It checks the intact-support invariant at each
first hit, coverage, the answer, actual scan counts and the inequality.
Median and extreme pivot choices are supplied for free in these tests.

## Reversing the staircase

Use the same rule at every node of a chain or a complete binary tree.
Each node adds two private labels and deletes one minimum. Forward
priority is descending postorder (children first). Reverse priority
reverses the entire list. Capacities stay fixed.

**Reversing a chain makes a single global threshold sufficient.**
For m nodes the top m items satisfy every prefix quota i, since
at most max(0,2i−m) are in the first i pairs. Thus they form a basis.

More generally, whenever the heaviest r items of a rank-r instance
are a basis, the uniform pivot solver takes at most 4n comparisons in
expectation. A split after j items gives a free heavy part if j ≤ r
and a rank-zero light part if j ≥ r. For j = n the lightest pivot
is simply removed in a binding component. The surviving problem
inherits a feasible heaviest basis by restriction or contraction.
Removing loops and coloops preserves the property, as does passing
to each direct summand, since the basis restricts to a basis there.
Thus the total remaining population is at most max(j,n−j). Apply
the [four-credit sum](../../LinearMatroid/PivotDepth.lean) to population
in place of incidence count, using t = n−j. For an input promised
to satisfy this property, plain linear selection also suffices.

**Both orientations of the balanced tree require Ω(nh) fresh scan
comparisons.** In fact any priority order in which every subtree is
an interval works. Consider an untouched subtree v of height j and
depth d, counting edges from the root. Let c be its quota. For any
ancestor u at distance a ≤ d, write B for the sum of the capacities
of the sibling subtrees along that path. Then

    quota(u) = c + B + a,
    independent elements in u outside v ≤ B + 2a.

Consequently u retains positive capacity whenever c > d, even if
both private items of every ancestor precede v. The first-hit proof
above applies to all such v. We need only the top ceil(h/2) levels.
There j = h−d > d and c = 2^j−1 ≥ j. Each level contributes at
least n/2 incidences. Charging just those levels as before gives

    C ≥ n ceil(h/2) / 4 ≥ nh/8.

[PivotTree.lean](../../LinearMatroid/PivotTree.lean) proves the ancestor
arithmetic and the truncated charge under the same nested-cover
hypothesis. The interpretation in terms of independent sets and
the recursion is a written argument.

### Reproducible experiment

Run `python3 -B scripts/check_orientations.py`. Entries are mean weight
comparisons per label for 30 seeded uniform-pivot runs per cell.
The tests compare every answer to independent bottom-up truncation
and check that the required supports are intact at their first hit.

| Labels | Chain forward | Chain reverse | Binary forward | Binary reverse |
|---:|---:|---:|---:|---:|
| 14 | 2.714 | 2.071 | 2.105 | 2.338 |
| 62 | 5.435 | 3.068 | 3.941 | 3.844 |
| 254 | 8.136 | 3.178 | 5.250 | 5.273 |
| 1,022 | 10.783 | 3.154 | 6.733 | 6.638 |
| 4,094 | 13.572 | 3.420 | 8.090 | 8.005 |

The standalone solver reproduced the figures obtained with quick.py
at b37dbf4 on the separate randomised branch. The timing of structural
operations is outside this experiment. Nothing in the lower bound
prevents using comparisons across scans or certifying a proposed
answer before the first scan.

[Adaptive switching on staircases](../sampling/HYBRID_STAIR.md) shows why fresh
half-samples and pivot scans can stall together, and how a paired
sample escapes the bound.
