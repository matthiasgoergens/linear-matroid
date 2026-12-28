# A sparse sample for arbitrary two-ended trees

The [local pivot method](LOCAL_PIVOTS.md) loses a little at every batch.
Here are two ways to deal with that loss. The first gives a complete
algorithm. The second removes pop rounding altogether but can still
produce a large sample.

## 1. Keep going down before pruning

**Theorem.** In a closed tree with n labels orient the order so that
at least half of the labels leave by minimum pops. With at most 4608n
comparisons one can construct and solve a chain of samples whose last
tree has at most (2304² n)^(1/3) labels. Its rejection set certifies
at least n/4 original rejections. No bound on the original batch count
or tree height is needed.

The final sample is small because of comparisons made during the
descent. We do not get this guarantee by drawing a uniform subset of
that size. Nor does the theorem require finding the exact answer to
any intermediate sample.

**Algorithm.** Start with B = 2304. On a tree with m labels:

1. If m ≤ B, determine its order and return the set of rejected labels.
2. Apply the [exact block summary](TWOPATH.md) with parameter B. This
   preserves all final statuses and provides sorted arrival lists.
3. Make the [eight-wide sample](../../paper/sample.tex). Save the certificates,
   one per representative. Continue on that sample with parameter 2B.
   **Keep the same orientation**, even if minimum pops are now rare.
4. On the way back, replace every returned label by its certificate.
   Return the resulting union. Leave all unmarked labels undecided.

The usual proof says that rejection of a representative implies rejection
of every member of its certificate. This statement concerns one
representative. If we know only some of the rejections, we can still
expand all of them. The certificates at each step are disjoint.

**Proof of size and comparisons.** Let h be the number of summarised
batches and t the next sample size. Batching and sampling give

    Bh ≤ 18m,       8t ≤ m + 7h.

In particular 4t ≤ m. Thus B²m never increases, and the terminal size
u satisfies u³ ≤ B_terminal² u ≤ 2304² n. The charge Bm for each
batching step or terminal solve drops by at least half from one level
to the next. Their sum is at most 4608n.

**Proof of coverage.** On entry with m labels, d actual minimum pops,
and parameter B, let a be the number of certified labels returned.
The invariant is

    B(d − a) ≤ 576m.

The terminal case has a = d. If the child has e actual minimum pops
and returns b labels, then

    d ≤ 8e + 7h,        8b ≤ a + 7h.

The first error is from flooring minimum counts. The second is from
short certificates at the beginning of arrival lists. Using the child
invariant gives

    B(d − a) ≤ 8B(e − b) + 14Bh ≤ 2304t + 252m ≤ 576m.

The last step uses 8t ≤ m + 7h and 2048h ≤ 18m. At the top this loses
at most n/4 of the original d ≥ n/2 rejections. This is where growing
the blocks matters. With fixed B, the induction would have to pay
nearly the entire previous error allowance before paying for this level.

Prune the marked labels from the original tree using [cancellation](../../paper/sample.tex).
Start again with B = 2304 and choose the orientation anew. Residues
shrink by a factor of at most 3/4, giving 18432n comparisons in all.
This loose constant buys a short proof using all-pairs local queries.
The [existing solver](DIRECT.md) has better constants. The point here
is the shape of the computation, one chain of samples per round and
only one residual problem.

## 2. Exact pop counts with multiplicities

Here is a different rule that needs no change to the operation counts.
Within a batch, replace the priority of each label by its group's
minimum. Physically we can keep just a representative with integer
multiplicity. Run the original min and max requests on these copies.
A single representative may now have copies in both output sets.

**One-copy lemma.** Let original priorities be w, lowered priorities v
with v(i) ≤ w(i) everywhere. Suppose x arrives in the same batch as
all copies at some new priority Y, and w(x) ≤ Y. If even one copy at Y
is rejected, then x is rejected in the original execution.

To see this, compare the full live count strictly below w(x) with
the modified live count strictly below Y. The former is at most the
latter on arrival. Melds add counts and both runs use the same monotone
update q ↦ min(N,(q−K)₊). Until the first rejection at Y, some copy
must survive every previous batch on this path. After minimum pops
there are then fewer than N modified items below Y. Thus x, if still
live, fits in the original bottom N. At the first rejection at Y there
are fewer than K modified items below Y, so the original minimum pops
take x if it is still present. Original priorities are distinct.

**Application.** Divide each arrival list into blocks of at most 4g
labels, full except possibly the last. Within a block of size s set
widening parameter r = ceil(s/4). Use linear selection to form up to
four consecutive groups of r items in priority order, with a possibly
short last group. As in the local algorithm each minimum certifies
itself and the preceding group's nonminimum members in this block.
The lemma applies to each of those witnesses.

For a nonfirst group a single hit certifies r labels, at least its
rejected multiplicity. A first group certifies one, losing at most
r−1 < s/4. Summing, at least d−n/4 rejections are certified, regardless
of the number of pop phases or batches. With A nonempty arrival lists
the number of distinct representatives is at most n/g + 4A.
Singleton arrivals can still give n representatives. This distinction
between the number of arrivals and the number of pop phases matters.
The multiplicity variant by itself does not solve the sparse-sample
problem for the staircase.

## Proofs and checks

* [Descent.lean](../../LinearMatroid/Descent.lean) proves the comparison-tree
  statements `bounds`, `descend`, `quarter` and `solve` from the existing
  block, sample, pruning and duality theorems. The chain records each
  sampling plan and the known order at the terminal tree.
* [WeightedPivots.lean](../../LinearMatroid/WeightedPivots.lean) proves
  `one_copy` for threshold semantics, including mixed outcomes and
  arbitrary branching. The group construction and volume corollary
  for multiplicities above are written arguments.
* [scripts/descent.py](../../scripts/descent.py) implements both methods. Run
  `python3 -B scripts/check_descent.py`. On the seeded 50,000-label branching
  case, the first chain has sizes 50000, 6258, 786 and the residue has
  17617 labels. Both orientations of a 5000-label staircase start
  with 627 representatives. These are comparison-model experiments.
  The recursive Python tree traversals can hit stack limits and Lean
  does not certify this Python implementation or its RAM time.
