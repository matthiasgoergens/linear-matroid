# Even approximate winner runs can cost sorting

The separators in [alternating end peels](ALTERNATING_PEEL.md)
could all be dropped at negligible cost. Here is a sharp erasure
tradeoff on a new family. It applies even to the
[flat prefix](FLAT_PREFIX.md) regime of the general problem.

Suppose an algorithm may return any ordered partition of the labels.
Measure its error e by the **fewest deletions** making the surviving
blocks consecutive in true weight order and each entirely winners
or entirely losers. Empty blocks disappear. Missing labels count as
deletions. The algorithm need not identify the deletions or say which
blocks are winners. Alternatively require only that each surviving
block consist of clones.

There are connected laminar matroids on N labels and distributions
on their orders such that, for either task and any randomised
algorithm using C comparisons,

    E C + (log₂ t) E e ≥ (N−2)/4 · log₂ t − O(N),   N = 4t⁶+2.    (1)

The expectations include the input and the coins. Thus expected
linear comparisons require expected deletion of at least
N/4 − O(N/log N) labels. Deleting (N−2)/4 suffices with zero
comparisons on this promise. Every input has the following features.

* The very same basis wins and its complement is a basis.
* Every prefix P satisfies 0 ≤ 2r(P)−|P| ≤ 2√N.
* There is a binary tree of consecutive intervals with total
  internal [fair-mask deficit](PRUNED_FORECAST.md) O(N). Each
  leaf consists of clones and has a unique basis in its slice.

The algorithm can know the optimum and the construction. Even a
menu of 2^O(N) proposed partitions, taking the **best** one in
hindsight for each input, still requires the same asymptotic
erasure fraction. Thus an approximate ordered forecast can cost
too much well before [repair](../repair/SQUARE_REPAIR.md) becomes relevant.
A Hamming prediction of the basis alone is free on this promise.

## One copy

Take t = 2^m ≥ 2 and b = t². A copy has 2tb ordinary labels and
t departments of 2b labels each. Select 2tb in total with at most
b per department. Rank is the minimum of the total quota and the
number of ordinary labels plus the sum of capped department counts.

Each displayed letter denotes a block of b labels, cheapest first.

    P₁ A₁ B₁   P₂ A₂ B₂   …   Pₜ Aₜ Bₜ   Qₜ … Q₂ Q₁

The P's and Q's are ordinary. A_i and B_i form department i.
All P's and A's win, all B's and Q's lose. In particular a member
of P_j and a member of B_i have opposite status and are not clones.
Swapping an ordinary label for one member of a circuit of b+1
department members makes it independent.

Only the P labels move. In each of b public lanes independently
permute t labels among the P blocks, one in each, using lane
order inside each block. There are (t!)^b equally likely inputs.

## Copies, connectivity and flatness

Concatenate t³ independent copies, then two extra labels in fixed
order. Take the direct sum of the copies and the two free elements,
truncated by one rank unit. This is laminar. It is connected because
any two distinct labels are independent before truncation and extend
to a basis there, which becomes a circuit. The first extra label wins
and the second loses. The winners and losers each form a basis.
In particular all prefix excesses are nonnegative. A finished copy
contributes zero excess. A partial copy contributes at most its size
4t³ ≤ 2√N, and the last two labels produce excess at most one.
The department circuits used above still distinguish the two types.

## The cost of erasing all witnesses

Given an output, send an N-bit deletion mask achieving its error.
In each copy call i live if at least one member of B_i survives.
Mark a P label exceptional when deleted or when its own index is
not live. Marking costs at most e exceptions over all copies.
For a live index we charge the deleted P labels themselves. For a
dead index we charge all b members of P_i to the b deleted members
of B_i. These bills are disjoint.

Send another N bits naming the exceptions and m bits per exception
giving its block index. Every other P label has a surviving witness
in its own B block. It precedes a surviving member of B_i precisely
when j ≤ i, where j is its true index. This comparison is readable
from the output since the two surviving labels cannot share a block.
The first live i for which the answer is yes is j. Thus the message
recovers every permutation. No need to know j to choose the witness.

Fix the algorithm's coins. Its binary transcript is self-delimiting
at the leaf, and the two masks give the length of the rest. The
expected length is at least the log of the input count. Using
log₂(t!) ≥ (m−2)t gives

    E C + 2N + m E e ≥ t³ b log₂(t!) ≥ (N−2)(m−2)/4.

Average over the coins to obtain (1). A menu index in place of the
transcript costs just the log menu size rounded up. For the converse
drop all P's and use the known remaining order as singleton blocks.

## Why the internal deficit is linear in total

In each copy successively peel P_i, A_i and B_i from the left,
then Q_i from the right, ending when one block remains. Each peeled
leaf has rank zero or full rank in its slice. Inside the copies,
the final truncation never binds since the extra labels are last.

At an internal node let n be its remaining ordinary count, q the
sum of the capacities of untouched departments and c the remaining
total rank after contracting the earlier prefix. Each full round
removes 2b ordinary labels, one department and 2b winners. Within
a round the P peel removes b winners and b ordinary labels, the A
peel removes b winners and b untouched capacity, and the Q peel
removes b ordinary losers. Hence

    2c = n + 2q   or   2c + b = n + 2q.

The interval still spans this residual rank, since only Q blocks
were discarded on the right. A fair mask selects s ordinary labels,
z labels in untouched departments and d ≤ b in a possible spent
department. Let f be the sum of positive excesses over b among the
untouched department sample counts. The rank of the sample is
min(c,s+z−f). Its distance H to the closest basis satisfies

    H = s+z+d+c − 2 min(c,s+z−f),
    2H ≤ |2s−n| + 2|z−q| + 4f + 3b.

Both centred walks have length at most 2tb ≤ 2b², so each absolute
walk has mean at most 2b. Each untouched department has expected
excess at most t by the same bound for 2t² coins, divided by two.
Thus E f ≤ t² = b and E H ≤ 6b. There are fewer than 4t internal
nodes per copy.

Join the copy roots by a balanced binary tree and attach the last
two labels as a separate two-leaf subtree at the global root. On
unions of copies the deficits add by direct sum. The joining levels
therefore cost O(t³ b log t) = O(N) in total. Charge the global
root and extra subtree by size. This proves the tree claim.

## What the lower bound leaves open

The bound only concerns consecutive output. On arbitrary orders of
this matroid one can select the cheapest b members per department,
then the cheapest 2tb remaining per copy, then truncate at the root.
These selections take O(N) comparisons altogether. Even discarding
all B's on the displayed inputs is affordable by this method.
The erasure lower bound says why requiring the algorithm to keep
almost every label in an ordered summary would rule out this tactic.

[ErasedPeel.lean](../../LinearMatroid/ErasedPeel.lean) checks the exception
bill, uniqueness from surviving comparisons, the slice inequality,
department and aggregate bounds, the prefix arithmetic and factorial
estimate. The fair-walk estimate is in
[AlternatingPeel.lean](../../LinearMatroid/AlternatingPeel.lean). The tree,
matroid and prefix-code arguments are written proofs.
