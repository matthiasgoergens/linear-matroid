# A tree of quotas can have arbitrarily deep packings

Use [packing depth](PACKING_DEPTH.md) with the default base case
of **all** connected matroids of size at least 2048. Its levels
are unbounded even on laminar matroids. These examples admit
[deterministic linear comparisons](../heaps/DIRECT.md). In particular the
structural bound alone cannot settle the general conjecture.
Exempting laminar matroids at level zero avoids this example.

## Construction

Start with M₀ = U(2048,4096). At step j let s = |Mⱼ|. Take
t = 8·2^s disjoint copies of Mⱼ and truncate their direct sum
by n/(16·2^j) ranks, with n = ts. This is M_{j+1}. Each step
adds just one upper quota at the root. The sizes ensure integral
truncations. Rank density starts at 1/2 and stays above 3/8
since the successive drops sum to 1/8.

We show that Mⱼ is at level j. We need a stronger induction
statement allowing damage to accumulate when passing from one
level to the next. In a matroid of size n count the damage of
deleting D and contracting C disjoint from D as

    |D| + rank(C).

At damage at most αⱼ n, with αⱼ = 1/(128·2^j), the minor with
all loops removed is connected and at level j. Deleting newly
created loops costs nothing since one may contract them instead.

The base case follows directly. Contracting at most 32 ranks
and deleting at most 32 labels at this budget leaves a uniform
matroid with positive rank and corank on more than 2048 labels.

## Truncation keeps a large block together

At step j+1 write u = n/(2048·2^j). The initial damage is at
most 8u. The level test further removes q labels and uses a
partition with q+K ≤ u, since its size is measured after the
initial damage. Combined damage is at most 8u+q. Contractions
charge their rank increments, and deletions of disjoint labels
do not affect the rank of the contracted set.

The minor remains a truncation of the corresponding minor of
the direct sum. Indeed, if the initial cap is c, contracting
C of rank below c changes the cap to c−rank(C), by subtracting
the contracted rank from the minimum formula. Deletion preserves
the cap. The current cap r is greater than 3K, and the remaining
direct sum has rank exceeding r by at least 128u−9u > K.
Before the additional removals this strict truncation gives
connectivity on the nonloops. Any two independent nonloops
extend to an independent (r+1)-set before truncation, which is
a circuit afterwards. Parallel pairs are already circuits.

For any union of blocks the two sides have ranks a,b before
truncation. Then

    a+b > r+K,      min(a,r)+min(b,r) ≤ r+K.

Thus at least one side has rank at most K. Take the shortest
prefix of blocks with rank above K in an arbitrary block order.
The preceding prefix and the remaining tail each have rank at
most K. The complement of the last added block has rank at most
2K by subadditivity. It must in fact have rank at most K, since
the other side has rank at least r−2K > K.

## Find the packing on this block

Contract that complement at an extra cost of at most K. The
total damage is now at most 9u. This is also the damage in the
untruncated direct sum, since the contracted set never reaches
the cap. Hence damages add across the t children.

A child exceeding its allowance αⱼ s costs more than 16u/t.
Consequently at most 9t/16 children are over budget. Retain
any t/4 good children, deleting all others. Their entire
remaining ground has size at most n/4, below the remaining
cap (at least 3n/8−9u). The truncation has disappeared. After
removing loops, each retained summand is at level j by induction.

All these summands lie in a single block and have size at most s.
Their total packing weight is at least (t/4)·2^(−s) = 2.
This proves the required strict inequality after every allowed
choice of edits and partition, finishing the induction.

The [Lean file](../../LinearMatroid/PackingDepth.lean) checks the
two cut inequalities and the count of surviving children.
The matroid construction and induction are written proofs.
