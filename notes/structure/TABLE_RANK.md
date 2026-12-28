# Linear comparisons from a tree of submodular tables

See [interface probes](TABLE_PROBES.md) for logarithmic dependence on width.

The [two-heap proof](../heaps/TWO_HEAPS.md) used three corner runs to compress
a path. A different representation lets us handle **any fixed number
of heaps**. It also applies directly to rank problems given by
minimising a sum of local submodular costs. Constants here are large.

## Model and theorem

Take a rooted binary tree. Each edge carries up to k auxiliary bits
shared by its endpoints, with no other occurrences. Each vertex v
has a disjoint list of m local labels and a finite integer cost table

    C_v(s,p),   s ⊆ {1,...,d_v},   0 ≤ p ≤ m,

where s is the set of ones among the d_v ≤ 3k incident bits.
Require joint submodularity on the product of the Boolean lattice
and the chain (meet and join take coordinatewise minima and maxima).
Every increment in p must be zero or one. Thus at any fixed p the
table is submodular in s, and each increment is nonincreasing in s.
Conversely these properties imply joint submodularity, by summing
the increment inequalities and using submodularity at the smaller p.

First consider a single label per vertex, allowing empty vertices.
To evaluate rank on X, put p equal to the local count in X, minimise
the sum of tables over all edge bits and subtract the minimum for
the empty set. The more general ordered-list convention is given below.

**Theorem.** For fixed k, deterministic O_k(n) comparisons suffice
for a minimum basis. The tree height and number of empty vertices
are unrestricted. Rank calculations and all other noncomparison
work are free. Break ties by public ID.

The result also allows lists of any fixed bounded length in a supplied
internal order compatible with the input, using the rank convention
below. The auxiliary lists created by the algorithm are already
sorted. For singletons no order promise is needed.

## Why this is a matroid, including on unsorted subsets

For an arbitrary subset X of labels, replace the local entry by

    min over z = 0,...,m of
        C_v(s,z) + |{i > z : the ith local label belongs to X}|.     (1)

For a local prefix of length p this is C_v(s,p). Moving z below p
can save at most p−z and moving above p cannot lower the cost.
The extra term in (1) is submodular jointly in z and the subset bits,
since the cost of including i decreases as z increases. Minimising
out any coordinates preserves submodularity: take minimisers for two
arguments and test their meet and join. The resulting global minimum
is integer, monotone in X and increases by at most one per added
label. After normalisation it is therefore a matroid rank.

This convention matters. A table entry depends on the **prefix**
position. Treating every subset as a prefix of the same size would
require concavity in p, which we never assume.

**Minors.** For a contracted local set A and surviving indices
i₁ < ... < i_l after deletions, use the table

    min_z C_v(s,z) + |{i in A : i > z}| + |{j ≤ p : i_j > z}|.

It has the required properties by partial minimisation, with unit
increments. It agrees with the minor on every prefix. In fact (1)
recovers the exact minor on arbitrary subsets too. At fixed z the
last count is (p−h)₊, where h surviving indices are at most z.
Extending again minimises (p−h)₊ plus the number of selected
surviving indices after p. Choosing p=h attains the number after h,
and no choice can improve it. Normalisation takes care of contraction.

**Dual.** Reverse the key order and the local lists, complement all
bits, and use p + C_v(complement s,m−p). The properties persist.
On prefixes this is the dual rank formula up to normalisation.
For arbitrary subsets, substituting z'=m−z in (1) gives the same
identity since z plus the number selected after z equals the total
selected plus the number unselected through z.

## Compression

Write d = 3k, T = 2^(2^d), L = 4(T+1), H = T+1 + L d² and
B = 1024H. For a larger initial constant list bound increase B.
Keep input lists of length at most B in all recursive calls.
Sort directly if n ≤ B. Otherwise orient by duality to have rank
r ≥ n/2.

Compress the tree into connected pieces. Retain the skeleton of
subtrees with more than B labels. Its t terminal subtrees contain
at most 3B labels each, and t ≤ n/B. Its t−1 binary branch vertices
are pieces by themselves. On each of at most 2t−1 unary stretches,
a step includes its vertex and the entire small side subtree, if
present. Accumulate from the bottom until reaching B labels, then
start again. A step contributes at most 2B, so chunks have at most
3B labels. Keep the last partial stretch even with zero labels.
The number m of pieces is at most 6n/B. Each piece has at most
three boundary edges, so the bound d on incident bits is unchanged.

Sort the labels inside each piece together. For every boundary state
and every local prefix minimise over all internal edge bits. This
gives one new table. The old local counts are nondecreasing functions
of the new prefix length, hence preserve meet and join. The sum is
jointly submodular before minimisation and remains so afterwards.
One label changes one term by at most one. Thus the compressed
tables are admissible. They give precisely the original ranks on
actual prefixes, including the full and empty sets. **Only this
agreement is needed.** They may define a different matroid elsewhere.

## Rounding while preserving submodularity

Within each piece give a label its bit-valued function

    h(s) = C(s,p+1) − C(s,p)

at its own position p+1. There are at most T types. Group successive
labels **of each type** in eights, using the first of each group,
even a short last group, as representative. Keep representatives
in their actual local order. Use the new table

    C'(s,u) = floor(C(s,0)/8) − L |s|²
              + sum of h(s) over the first u representatives.

For any actual prefix let p,u be its original and sample counts.
In each type the representative count is the ceiling of the full
count divided by eight. Thus

    C'(s,u) = C(s,p)/8 + e(s) − L |s|²,       |e(s)| ≤ T+1.       (2)

This applies to every local sample prefix, by cutting just after
its last representative or at zero. For incomparable bit sets the
negative square contributes submodularity slack at least 2L, since
the slack equals twice L times the product of the two difference
sizes. This covers the four possible errors in (2). Comparable
arguments give equality at fixed u. Increments are the original
nonincreasing bits h, proving joint submodularity. A new list has
length at most 3B/8 + T ≤ B. The sample is an instance of the same
problem with s₀ ≤ n/8 + Tm labels.

## Why winners are safe

At a fixed global prefix let F be the sum of compressed costs
divided by eight, and let F' be the sampled sum. By (2), F'−F
is strictly decreasing under proper inclusion of the global set
of one bits. Each changed local term decreases because L > 2(T+1).
For an old minimiser a and a new minimiser b, submodularity gives

    F(a ∪ b) ≤ F(a) + F(b) − F(a ∩ b) ≤ F(b).

Thus b must contain a or its union with a would strictly improve F'.
This applies before each representative and at both endpoints.

For integer costs, adding a bit h raises the minimum exactly when
h is one on **all** old minimisers. Other states were at least one
unit above the minimum. Apply this test to the original unscaled
costs and the sample costs just before a winning representative.
As h is nonincreasing in the bits, the containment just proved
makes this label a true winner.

Earlier labels of the same type in that piece also win. Indeed
greatest minimisers exist by closure under union and can only grow
along the order. For an earlier optimum a and a later greatest
optimum b, the same union inequality applies because the intervening
increments sum to a nonincreasing function. Hence a ∪ b is also a
later optimum. This proves a ⊆ b. Apply the bit test again.

## Recursion

Solve the sample recursively. For each winning representative mark
it and up to seven immediately preceding labels of its own type
in that piece. Windows do not overlap. With b₀ sample winners and
a₀ marks we have

    r ≤ 8b₀ + 16Hm,       8b₀ ≤ a₀ + 7Tm.

The first inequality compares the minima at full and empty prefixes
using the uniform absolute bound H per piece in (2). The second
loses at most seven marks per type per piece. Contract all marks in
the original oriented expression, solve recursively on the survivors,
adjoin the marks and undo the orientation. The size inequalities give

    s₀ + n − a₀ ≤ 5n/8 + (8T + 16H)m ≤ 4n/5.

Induction proves exactness. Every level spends linear comparisons
in its own input size sorting disjoint pieces of size at most 3B,
with a constant depending on k. No interleaving is learned. This
proves the theorem.

## Any fixed number of heaps

Use l ordered bins. Meld corresponding bins. At any time move the
most expensive items from bin i to i+1 or the cheapest from i+1
to i. Counts are prescribed and clipped using known bin sizes.
Report all final bins. For fixed l the deterministic comparison
cost is linear.

For a cheap prefix let F_i count its labels in the first i bins,
including F_0 = 0. Each instruction changes just one coordinate.
A move to the right leaving c items in bin i sets

    F_i := min(F_i, F_{i−1}+c).

A move of q to the left sets F_i := min(F_i+q, F_{i+1}).
Meld adds vectors, and a fresh item in bin j contributes the
selected bit times [i ≥ j].

To compute one final coordinate use a state index i from 0 to l
on each edge. At a meld require both child indices equal the
parent index. At a transfer require the child index equal the parent
except for the one optional neighbouring transition in the formulas.
Charge the indicated constant on each transition. Pin the requested
index at the root. Minimisation now gives the desired recurrence.

Here are finite submodular tables implementing the constraints.
Encode i by bits [i < j] for 1 ≤ j ≤ l. Require consecutive bits
to be nondecreasing. Equality and pinning are unary conditions or
pairs of implications. At a transfer all bits except one must
agree between the two indices. Leave bit i free at a rightward move
and bit i+1 free at a leftward move. For a rightward move require child index
≤ parent index, for a leftward move the reverse. These are bit
implications. For a rightward move the cost c times the difference
of child and parent bit i charges the exceptional transition. For
a leftward move charge q times the indicator of parent index i
(the difference of adjacent bits i+1 and i), minus q times the
difference of parent and child bit i+1. All these charges are modular.
Each violated implication costs a sufficiently large finite penalty
times the antecedent bit times one minus the consequent bit, a
submodular term. Use a penalty larger than the total range of all
nonpenalty terms. A feasible assignment always exists. A leaf's
increment is one minus bit j, as required. This uses at most l
bits per edge. Solve for each nontrivial coordinate and difference
the nested greedy answers.

## Scope

The result concerns a **bounded interface**. Every matroid rank
can be written as a minimum of r(S) + |X − S| over sets S. This
does not supply bounded interfaces for the cost r(S). The proof
does not establish linear comparisons on arbitrary matroids.

[Lean](../../LinearMatroid/TableSampleRank.lean) checks the prefix extension
inequality, squared bias margin, rounding arithmetic, minimiser
containment implication, bit test and recursive shrink arithmetic.
The table construction, full recursion and heap application are
written proofs.

The last three Lean lemmas also check the free bit and both modular
transition costs. [Finite checks](../../scripts/check_table_rank.py) exercise the
bit encoding and the one-sided sample on three-factor paths. They
do not implement the recursive compiler.
