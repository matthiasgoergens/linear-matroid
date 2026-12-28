# Testing a list of approximate bases

[Exact candidates](RARE_SCALE.md) can be compared two at a time by
one symmetric exchange. With errors allowed, the same comparison
might only expose one wrong prediction. Here we give an exact criterion
for what any test confined to a set A can accomplish. It works on
arbitrary matroids, including nonrepresentable ones.

## The best completion of a local order

Let B be any proposed basis. Write err(B) = |G − B| for the number of
missed members of the minimum basis G, with a strict weight order.
Given just the relative order π of the labels in A, construct

    N_B = (M / (B − A)) restricted to A,
    e_B(π) = |greedy(N_B,π) − B|.

**Theorem.** e_B(π) is the minimum of err(B) over every order on the
full ground set inducing π. In particular this penalty is monotone as
more labels are inspected in their actual relative order.

First delete the uninspected labels outside B. Every true winner in B
remains a winner, and rank is unchanged. Now contract the uninspected
labels in B. Every remaining greedy winner after contraction was a
winner before it, by diminishing returns applied to its cheaper prefix.
Thus neither step increases the number of winners outside B.

For equality give all labels in B − A first priority, then present π,
then all remaining labels. Greedy takes the initial independent set,
runs exactly the local test and takes nothing from the last group,
since all of B has already appeared. The completions used by different
candidates may be quite different.

This also handles a partial transcript on A. Minimise the penalty over
its linear extensions. All the reasoning, including this search, is
free in the comparison model.

## A tournament for balls of radius k

Two centres B,H can be distinguished with certainty under a promise
of at most k misses at one centre, using only comparisons inside A,
exactly when

    min over orders π of A of max(e_B(π), e_H(π)) > k.           (1)

Here distinguish means rule out one of the two balls. Sufficiency
follows by sorting A once. Necessity follows by completing the same
local order separately for each centre. Even an adaptive search inside
A sees the same answers. If the centres are farther than 2k apart,
the balls are disjoint as well.

Search for A using only the matroid and centres. Given L centres, if
every pair has such a witness of size at most t, at most L−1 tests
reduce the list to one centre without ever discarding a correct promise.
The cost is O(L t log(t+1)). This permits a different A at every duel.
For k = 0 a symmetric exchange supplies two labels.

It suffices to have witnesses for pairs farther apart than D ≥ 2k.
Keep eliminating such pairs until none remain, then choose any remaining
centre. Its error is at most k+D whenever the list covered G, by the
triangle inequality. Unlike merging nearby centres at every round, this
incurs the distance allowance just once.

### Consequences for the general problem

* On every instance, lists guaranteed to cover G with k+D ≤ n/96
  and linear total list generation and comparison cost would suffice
  by [prediction and repair](../repair/PREDICT.md).
* Under any prior with V > n/192, suppose instead that a list covers
  with probability at least a constant β > 0. If the above tournament
  costs O(n) and (k+D) log n (1+log log n)² = O(n), this gives a
  [positive learning rate](POSTERIOR.md). Indeed run the
  [single-prediction repair](../repair/REPAIR.md) on the final centre, truncating
  at twice its uniform expected bound for covered inputs. On each
  covered input it finishes with probability at least 1/2 by Markov.
  Whenever it finishes, the exact answer is known. Every such leaf
  earns at least V²/n in squared movement by the short-list argument.
  This experiment uses O(n) comparisons on every path. Average over
  the random coins to fix a tree with at least the mean gain.

The second condition can cover many more than linearly many possible
answers. A single radius-k ball in a balanced uniform matroid contains
at least binom(n/2,k)² bases. Neither statement guarantees that short
lists or small witnesses always exist.

## Three ways to get a cheap witness

Take A inside the symmetric difference of B and H. On each candidate
minor use the same cheap prefix P of the inspected order. Greedy
fills P to its minor rank, hence

    e_B + e_H ≥ r_{N_B}(P) + r_{N_H}(P) − |P|.                 (2)

If the right side exceeds 2k for **all** P of some fixed size, just
find that many cheapest labels by linear selection. One of the two
individual rank surpluses over |P ∩ B| or |P ∩ H| exceeds k.
This costs O(t) comparisons without sorting. In a uniform matroid take
2k+1 labels from each difference side and use the cheaper half.

At the opposite extreme, suppose |A| − r_M(A) > 2k. Compute the
ordinary optimum of the restriction to A. Each of its rejected
labels is a global loser. More than k of them come from one centre,
which can be discarded. The reversed dual gives the same rule for
large dual nullity. Sorting suffices, and any cheaper restriction
solver will do.

Finally if the two projected matroids coincide and have rank > 2k,
each local winner counts as a mistake for exactly one centre, so their
penalties sum to the common rank. More generally a common quotient of
rank > 2k suffices, since its winners are winners in both projections
by [quotient monotonicity](../structure/QUOTIENTS.md). On disjoint parallel pairs
take 2k+1 pairs where the centres disagree. One comparison per pair
is enough. The single-prefix test (2) alone can fail here, for example
when pairs occur consecutively.

## Why both sides being exchangeable is insufficient

Here is a binary example at every size s ≥ 2. Take two disjoint bases
B and H of size 2s represented by the identity and the following block
matrix, respectively, over the binary field. P sends coordinate i to
i+1 modulo s.

    H = [ I          I ]
        [ I + P⁻¹    I ]

Inspect the first s labels of each basis, denoted bᵢ and hᵢ. In B
coordinates the inspected columns of H project to I when the last
s labels of B are contracted. In H coordinates the inspected columns
of B project to P when the last s labels of H are contracted. Indeed
adding the two block equations for H(u,v) = (x,0) gives P⁻¹u = x,
and then v is determined. This also proves invertibility.

Thus either centre can replace its whole inspected half by the other
one. Both local problems are disjoint parallel pairs. But their
pairings are different. The B test pairs bᵢ with hᵢ and the H test
pairs bᵢ with hᵢ₊₁. Take the local order

    bₛ₋₁, hₛ₋₁, bₛ₋₂, hₛ₋₂, …, b₀, h₀.

The B penalty is zero. The H penalty is one, from the wraparound.
The exact completion theorem gives two global orders realising these
two bounds. Hence this entire half of the input cannot distinguish
the balls even at k = 1. This concerns a particular A. It does not
rule out a much better choice on the same matroid.

## Checks

[LocalList.lean](../../LinearMatroid/LocalList.lean) proves the lower bound,
invariance on dropping uninspected labels, and attainment by the
three-part completion given the spanning property of B. The tournament,
comparison budgets and examples are written proofs.
[scripts/check_local_list.py](../../scripts/check_local_list.py) compares the formula against
20,864 exact minima over completions and verifies the binary construction
for s from 2 through 32, exhausting the inspected orders through s = 4.

[Seed sets and obstruction minima](SEED_ORDER.md) give an order-free
criterion and a linear comparison test from fractional packing.

[Sampling useful rows](DUEL_SAMPLE.md) bounds the required witness size
for every pair of centres in every matroid.
