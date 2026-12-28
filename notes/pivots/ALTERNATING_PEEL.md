# The depth term is necessary for ordered partitions

[Allowing deletions](ERASED_PEEL.md) still costs sorting on a new
family unless nearly a quarter of the labels can be dropped.

We cannot delete the depth term from [pruned forecasts](PRUNED_FORECAST.md).
Even on a connected laminar matroid there are inputs with all of the
following properties at once.

* A binary interval tree has total internal deficit O(N) on N labels.
  Every internal interval I even satisfies h(I) = O(√|I|).
* Every leaf consists of interchangeable labels, and its slice has
  just one basis. The **same basis** is optimal on every input.
* Finding **any** consecutive partition into clone classes, or even
  just the runs of winners and losers, takes Ω(N log N) comparisons
  in the worst case, including for Las Vegas algorithms in expectation.

Here a partition into clone classes may split a class into as many
pieces as desired. Only purity of the output blocks is required.
The same lower bound holds for any refinement of the winner and
loser runs. The statement concerns ordered output. Optimising this
matroid takes linear comparisons on **all** inputs.

## A meeting with one department quota

Take k = 4a for a positive integer a, r = k² and t = k/2.
There are 2r ordinary employees (the payload) and 2t members of
one department (the markers). Select r+t people, at most t from
that department. Thus N = 2r+2t. Rank on p payloads and b markers is

    min(r+t, p+min(t,b)).

This is a truncation of a partition matroid. It is connected.
Any two labels can be included in a set of r+t+1 labels meeting
the department at most t times, filling with payloads. This is a
circuit. The smallest circuits are t+1 markers, so even the girth
grows as Θ(√N). All payloads are clones. A marker is never a clone
of a payload, since swapping them would turn a circuit of t+1
markers containing that marker into an independent set. The ground
set splits into two bases by halving both groups. In fact the
complement of the fixed optimum is the other basis.

Name the markers A₁,…,Aₜ and B₁,…,Bₜ. In increasing weight order put
all the A's first. Take 2k successive payload blocks of k labels
each. Immediately after each of the first t blocks i insert B_i.

    A₁ … Aₜ | P₁ B₁ | P₂ B₂ | … | Pₜ Bₜ | Pₜ₊₁ … P₂ₖ

Greedy takes all the A's and the first k payload blocks. The B's
are already spanned when they arrive. In particular every B_i is
a loser separating two groups of winners.

Only the first t payload blocks vary. Divide their kt labels into
k public lanes of t labels. In each lane independently permute
those labels among the t blocks, one per block, using lane order
inside each block. This leaves the set of winners fixed.

## Information the optimum discards

In any consecutive partition into clone-pure blocks we can read
off whether each varying label precedes B_i, for every i. The
same is true for blocks pure by winner status. A label assigned
to block j precedes B_i exactly when j ≤ i. Hence **every valid
output identifies all k permutations**. This works even if we
give the algorithm the optimal basis, the entire layout except
the permutations, and all the unweighted data.

There are (t!)^k ≥ a^(ak) inputs. Since ak = k²/4, their log
count is Ω(N log N). For a uniform input, the binary comparison
transcripts of a correct deterministic algorithm form a prefix
code distinguishing them. Average over random seeds for the same
lower bound on the worst expected cost. Equivalently any public
prior on partitions gives some input total valid mass at most
1/(t!)^k, since the valid sets of outputs are disjoint.

On arbitrary inputs use linear selection to discard
the t heaviest markers. Select the cheapest r+t remaining
labels by linear selection. This is exact. The positions of the
discarded labels among the winners have no role.

## The cheap tree

At each step split off one leaf from the current interval, keeping
the rest as the next interval.

1. Peel the A's individually from the left.
2. For i from 1 to t peel P_i from the left, B_i from the left,
   then one payload block from the right.
3. The remaining k payload blocks split into two equal leaves,
   the remaining winners and the remaining losers.

Every leaf is clone-pure. Its rank increment equals either its
size or zero, so each leaf slice has a unique basis. All internal
intervals contain at least k² payloads. There are O(k) of them.

For any internal interval contract its cheaper prefix and restrict
to the interval. Suppose the prefix contains p payloads and u
markers. Let m count payloads inside the interval.
At all stages p ≤ r/2 and

    m + 2p ∈ {2r, 2r+k}.

This is where alternating the ends matters. Removing a left block
adds k to the expression and removing a right block restores it.
The prefix together with the interval still spans the matroid.
For a fair sample inside, let s count its payloads, z its markers
and w = min(z,t−u) the increment
in the capped marker count. The distance to a nearest slice basis is

    s + z + (r+t−p−u) − 2 min(r+t−p−u, s+w)
      ≤ |s − (r−p)| + z + (t−u)
      ≤ (|2s−m| + k)/2 + 3t.

The fair walk 2s−m has second moment m, so this averages to O(k).
Thus every internal h is O(√|I|) and the sum is O(k²) = O(N).
The varying payload labels occupy t distinct depths in equal
numbers. Their depth information alone recovers the permutations.
So the depth term can be tight in order of magnitude.

## Consequences and scope

The square-root estimate is only on the **chosen internal nodes**.
Long intervals inside the initial payload winners have full rank
and deficit half their size. There is no conflict with the
[all-interval sorting bound](REVERSE_FORECAST.md).

In particular the obstruction survives choosing the best valid
partition, allowing arbitrary refinements, and replacing structural
purity by actual optimal membership. Even grouping the optimal
basis by its exact runs can encode a sorting problem. A positive
approach could instead certify and remove the separating losers
before trying to find blocks. In this example selection within the
department does exactly that. The proof gives no lower bound for such
an adaptive procedure or for basis optimisation itself.

[AlternatingPeel.lean](../../LinearMatroid/AlternatingPeel.lean) checks
the rank arithmetic, discrepancy bound, fair-walk estimate by
summing over the coin cube, recovery from the marker comparisons
and factorial inequality. The matroid construction, tree layout,
counting of permutations and decision-tree argument are written
proofs.
