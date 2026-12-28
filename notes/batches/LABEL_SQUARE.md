# Predicting a basis when many elements share a weight

[Count repair](../repair/COUNT_REPAIR.md) now handles arbitrary repeated keys
and charges net errors in predicted win counts across the whole family.

[Two opposite samples](LABEL_LAMINAR.md) remove the height dependence
and give expected O(n log₂(2+r/n)) comparisons.

There are n keys in an unknown order. Each matroid element is an occurrence
of one key. Break ties by public occurrence ID. We want the actual
occurrences in the canonical minimum basis G of rank r.

**Theorem.** For laminar quotas of height h, expected O(n + 4^h r)
key comparisons suffice on every input, independently of the number
of occurrences. The answer is exact. This is linear for fixed height
and even for growing height whenever 4^h r ≤ n.

The key idea is to route leaves randomly up the tree without comparing
them. At the root we ask for a short list of likely winners. A general
reduction repairs errors, even if one key occurs among both winners
and losers.

## Prediction suffices in every matroid

Suppose on every recursive minor we can predict a basis B in expected
O(n+r) comparisons with uniform constants and

    E k ≤ r/200,    k = |G − B| = |B − G|.

Then exact optimisation takes expected O(n+r) comparisons. Conversely
the exact answer is itself a prediction.

Fix B. Call its occurrences rows and the rest outsiders. Sample each
**row occurrence** with probability 1/8 to form S. Sample each
**outsider key** with probability 1/8 to form T. All coins are
independent. Outsiders of a key share one coin, which has no effect
on rows of that key.

Let F(A,C) be the greedy basis after contracting rows B − A and
retaining only outsiders with keys in C. Omit contractions from the
answer. Its rank is |A|. With K the outsider keys, solve in this order.

    F(S,T)  ---- release rows ---->  F(B,T)
      |                                |
    restore keys                     restore keys
      |                                |
      v                                v
    F(S,K)  ---- release rows ---->  F(B,K) = G

Each corner has at most k winning outsiders, equivalently at most k
losing free rows. Restricting to T preserves winning rows of G.
Contracting rows can only suppress winners among remaining elements,
since it adds those rows to every greedy prefix.

### Horizontal arrows

Keep row i undecided if it loses in F(S ∪ {i},C). Otherwise certify
it as a winner in F(B,C) by releasing the remaining contractions.
The decision is independent of i's sampling bit. Sampled undecided
rows are precisely the losing rows in F(S,C), so at most 8k rows
remain undecided in expectation.

For sampled rows inspect the answer. For an unsampled i, releasing i
preserves all free winners and increases rank by one. In the restriction
retaining all rows and eligible outsiders, remove i from the basis
(B − S) ∪ F(S,C). The cheapest occurrence restoring rank is the new
winner, possibly i itself. Indeed all augmenting choices extend the
same retained winners, so greedy takes the cheapest with public ties.
Ask for these minima simultaneously.

### Vertical arrows

Keep key x if some outsider of that key wins in F(A,T ∪ {x}).
Otherwise delete all its **outsiders** in the target, since restoring
more keys can only suppress them. The decision is independent of x's
bit. At most k sampled keys survive, so at most 8k keys survive in
expectation.

For sampled keys inspect F = F(A,T). For each other key x test whether
some outsider e of key x raises rank over just the old occurrences
preceding e, working after the row contractions. Until the first new
winner, earlier outsiders of x have added nothing to the span. Thus
the first successful test finds a winner, and if none succeeds the
whole block loses.

Earlier members of F span the old prefix. Any e outside the span of F
passes automatically. Otherwise take its unique minimal support in F,
the fundamental circuit minus e. It passes precisely if some support
member comes later than e. Empty supports fail. Check same-key members
by ID **separately for each e**. For other members take the union of
their keys over all supports in the block. Compare x with the maximum
of this union if nonempty. One maximum per key suffices even when rows
of x interleave with outsiders of x.

Each arrow costs expected O(n+r) comparisons by
[shared extrema](../../THEORY.md#verification-and-sampling) on n keys and
at most n+r sets. For minima retain the earliest ID per key per set.

### Recursive bill

Recurse directly on the first corner. For each subsequent corner
contract rows certified by the incoming horizontal arrow and delete
outsiders rejected by the incoming vertical arrow, where present.
Recurse and lift by adjoining the certified winners. These fixings
agree with the canonical optimum. Run outgoing tests on the lifted
answer in the original corner.

Let s,t count sampled rows and outsider keys. Let v₁,v₃ count undecided
rows and u₂,u₃ count surviving outsider keys at the respective targets.
Remaining rows still form a basis.

| Child | Keys at most | Rank |
|---|---:|---:|
| F(S,T) | s+t | s |
| F(B,T) | v₁+t | v₁ |
| F(S,K) | s+u₂ | s |
| F(B,K) | v₃+u₃ | v₃ |

Summing keys plus rank gives at most 2t + 4s + u₂ + u₃ + 2(v₁+v₃).
Taking expectations conditional on B and then over prediction gives

    n/4 + r/2 + 48 E k ≤ 3(n+r)/4.

Define the children using ideal exact answers before exposing child
randomness. With fresh coins, expected total potential over the tree
is at most 4(n+r). Stop at rank zero. The tree is finite almost surely
since every internal node costs at least one unit of potential.
Induction on the finite tree proves correctness even though a child
can occasionally have its parent's full size.

### When predictions charge more for rank

More generally, take a fixed D ≥ 1 throughout the recursion. A predictor
costing O(n + D r) yields an exact algorithm with the same bound, with
no D-dependent factor hidden in the reduction. The rank column alone
sums in expectation to at most

    2 E s + E(v₁ + v₃) ≤ r/4 + 16 r/200 ≤ 3r/4.

Add D−1 copies of this inequality to the original potential bound.
Thus the expected total of n + D r is at most four times its initial
value. This matters when a large number of queries share the same keys.

## Nominating winners in a quota tree

Leaves are occurrences. Each internal node v permits at most c_v
chosen descendants. Height counts internal nodes on the longest
leaf-to-root path. Remove zero-capacity subtrees and empty branches.
Set the root quota to the actual rank r. Subtree rank on any set
is the minimum of the quota and the sum of child ranks, since we can
trim a union of independent sets to fit. Deletion removes leaves.
Contracting independent leaves subtracts their counts from all
ancestor quotas and removes them. Height never increases.

Give v exactly 2c_v bins. Each leaf supplies one wire. At each node
send each incoming wire independently to a uniformly random bin.
Each bin becomes one wire to the parent, carrying **all** leaves
routed to it. No comparisons occur on the way up. At the root
nominate the minimum occurrence of every nonempty bin, using one
batch of at most 2r shared minima.

Fix a true winner x and colour every earlier leaf red. At any node
the number of bins touched by red is at most twice the subtree rank
of red. This holds at leaves and follows upwards by taking the
minimum of the incoming bound and the number of bins.

Adding x raises red rank at the root. By the rank formula it must
raise rank at every ancestor, and the sum of red child ranks there
must be strictly below the quota. Thus at most 2c_v incoming wires
carry red. Condition on the routing below v with x still on a
red-free wire. Given its destination, each incoming red wire misses
that bin independently. The chance they all miss is at least 1/4.
Indeed split them into two groups of at most c_v each. Each group
misses with probability at least 1/2 by a union bound.

Hence x is nominated with probability at least 4^(-h). Repeat
6·4^h times independently. The union P of nominees has size at most
12·4^h r. Each winner is missed with probability at most exp(−6)
< 1/200. No independence across winners is needed.

Crucially, all trials can be routed before making a single comparison.
Ask for all root minima together. With D = 4^h we have at most 12 D r
sets, so shared extrema cost O(n log(2 + D r/n)) in expectation,
at most O(n + D r). This avoids paying for n keys on each trial.

Solve the restriction to P with the [ordinary linear comparison
algorithm](../heaps/DIRECT.md), trimming to the cheapest allowed survivors
at each quota using the two-ended heap program. Simulate occurrence
comparisons by key and ID. Extend the result arbitrarily to a basis
using independence tests. Every true winner in P survives restriction,
so this predicts B with the required expected error at an additional
cost O(D r). Keep D fixed at the original height bound in every minor.
The weighted reduction proves the theorem.

The height dependence comes from paying for possible collisions at
each level. This proof gives no uniform linear bound for unbounded
height or for arbitrary matroids. The ordinary solver already handles
unbounded height with comparisons linear in the occurrence count. Even constructing
the routing maps may take much more than n+r work.

## Evidence and scope

[LabelSquare.lean](../../LinearMatroid/LabelSquare.lean) proves the old-prefix
block test, the scaled budget inequality (allowing an extra 2k slack),
the weighted budget, the occupancy inequality and the per-level avoidance estimate.
The probabilistic composition, algorithms and recursion above are
paper proofs. Run the small-instance checks with

    python3 -B scripts/check_label_square.py
    python3 -B scripts/check_quota_routing.py

See also [ordinary prediction repair](../repair/SQUARE_REPAIR.md),
[whole-key filtering](../graphic/LABEL_FILTER.md) and the sharper
[partition bound](BATCH_SELECTION.md).
