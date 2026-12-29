# Predict directly from overlapping blocks by restoring one key

[Protecting one good winner per piece](BLOCK_GUARD.md) gives a different criterion using a single nearby extension instead of a sum over sampling scales.

[Block fitting](../rivals/BLOCK_FIT.md) estimated regional winner
counts from a prior. We can bypass the counts if the local cutoff
property persists on sampled orders. Blocks may overlap and the
witnessing block can change with every draw. No independence of
the winner bits is needed.

There is also a test on **arbitrary matroids without any blocks**.
We compute how often a sampled label loses but would have won
had its own coin been absent. This requires just one optimisation
on repeated keys and linear expected additional comparisons.
The statistic controls expected error on each fixed input. It
does not bound the error conditional on seeing a particular value.

## One experiment on every matroid

Use a strict cheapest-first order w with positive positions. Give
each label z a pool U(z) containing z and otherwise only earlier
labels. Fix pools before sampling. We need the two latest sampled
members per pool, using zero sentinels if necessary. For known
pools, two batches of [set maxima](../../THEORY.md#verification-and-sampling)
suffice. For example use weak predecessor sets of a comparison
transcript. We give another implementation below.

Sample independently with probability 1/D for integer D ≥ 2.
Give z the timestamp t(z) of its latest sampled pool member.
Compute the greedy basis W by timestamp with fixed public tie IDs.
For each sampled x let W⁻ˣ denote the result after removing just x
from the sample, keeping **all ground labels**. Report

    J = {x sampled : x ∉ W and x ∈ W⁻ˣ}.

For the true optimum G on n labels,

    E |W − G| ≤ (D−1) E |J|.                                  (1)

Every sampled true loser still loses. Its timestamp is its true
position, and all its true predecessors have timestamps at most
their own positions. Fix the other coins. A true loser winning
when absent therefore belongs to J when present. The absent coin
has D−1 times the mass. Sum over x. In fact equality holds with
J replaced by J − G, a generally hidden quantity.

The gap can be large. Take the uniform rank n/2 matroid on even n,
singleton pools and an input agreeing with the public IDs. Every
unsampled true winner wins by ID before the positive timestamps,
so expected misses are at most n/(2D). Yet if at most n/2 labels
are sampled, every sampled true winner belongs to J. Writing K for
sample size, the discarded expectation is at most
E[K 1[K>n/2]] ≤ 2 E[K²]/n ≤ 2/D + 2n/D². Thus for D growing with n
the right side of (1) is Ω(n). A large bill cannot certify hardness.

**Cost.** Put H = 1 + log* n, L = ceil(H log₂(2H)). With known
pools, both W and J take expected

    O(n + L n/√D)

comparisons on each input for 2 ≤ D ≤ n. In particular D ≥ L²
suffices for linear cost. Contract the public greedy winners at
timestamp zero and discard zero losers. The [repeated-key bound](../repair/ROOT_REPAIR.md)
with zero forecasts on m sampled keys of total rank at most n
costs O(m + L √(mn)). Average by Jensen. All structural computation
is free. The following step works even with very unequal group sizes.

### All removal tests in one batch

Let Bₓ consist of the labels using x as supplier, including x.
Removing x advances just these labels to their second timestamps.
For each x compare all their new keys (including IDs) to x's new
key cₓ. Let Aₓ be the members moving strictly before cₓ. This takes
at most n comparisons in total since the Bₓ are disjoint.

The new predecessors of x are precisely Aₓ together with the old
prefix strictly before cₓ. No old member of Bₓ lies in that prefix.
The old prefix has the same span as its winners. We need not learn
which winners they are. On subsets Z of W put

    f_A(Z) = r((W − Z) ∪ A) − |W − Z|.

This function is normalised since W spans, monotone since adding a
basis member increases rank by at most one, and submodular since
complementing the argument preserves submodularity and the size
term is modular. Its maximum is at most |A|. With Z the members
of W later than cₓ in old key order, x wins on removal precisely when

    f_{Aₓ + x}(Z) > f_{Aₓ}(Z).

Use [batched spanning](../batches/SPAN_BATCH.md) on both functions
per x. The columns are the old W keys and the centres are copies
of the cₓ. Put a centre just before its equal column if needed.
All comparisons are simulated with at most one underlying weight
comparison. The total function budget is at most
Σₓ (2|Aₓ|+1) ≤ 2n. The returned spanning sets give the two values
exactly, in expected O(n) additional comparisons.

More generally this batch works whenever each independent what-if
query advances one group and asks about one distinguished member,
with total group size O(n), given the original basis. Groups in
different queries may then even overlap. Use only groups in which
the old keys are all above the queried new key.

## An observable upper bound from blocks

Fix any public blocks. Call a loser x **exposed** in a timestamp
scan when every block containing x has a winner of strictly later
timestamp. A label in no block passes this universal test. Let X
be the exposed losers. A winner x is **terminal** if in at least
one incident block no winner has timestamp greater than w(x).
Let T be these winners. Notice the use of the actual key at x.

Require that U(y) include every label in a common block no later
than y. Just take the union of these prefixes and the singleton.
One may propagate these pools by union along known predecessors,
with IDs respecting that partial order. The resulting order still
extends it. With g blocks of size at most b and total incidence m,
the first two sampled pool members can be found in expected
O(n + mb/D) comparisons. Compare every sampled member to the labels
in its blocks, retain eligible members and propagate by unweighted
union. Finish with two batches of set maxima. The top winner
timestamp per block also needs just one batch, so both X and T
can be found with O(n+g) expected additional comparisons.

We have

    (D−1) E |J| ≤ E |T| + (D−1) E |X ∩ sample|.                 (2)

Indeed if x belongs to J, look first at the sample without x.
Restoring x can only increase timestamps and every changed one
ends at w(x). Every winner of timestamp above w(x) therefore
keeps its timestamp and wins again by diminishing returns. Unless
x was terminal before restoration it is now exposed. Pair absent
and present outcomes as in (1), this time charging terminal
membership on the absent side.

In one block the terminal winners witnessed there all belong to
a single sample gap. From the earliest such x to the last such y
in true order there can be no sampled block member in (x,y],
since it would push y's timestamp above w(x). For any integer
stride l ≥ 1 this gives

    E |T| ≤ g l + m exp(−l/D).                                (3)

Charge the final l positions of the stretch in each block directly.
Every other charged position starts an empty window of l following
block members. Count all such windows before inspecting any winners.
The stretch need not be known to the algorithm.

## A stronger bound using only one computed order

Let D = 2^h. For analysis thin from the entire ground set by h fair
halvings, giving scans Wⱼ with exposed sets Xⱼ and terminal sets Tⱼ.
The algorithm computes only Wₕ. Then for every integer a ≥ 1,

    E |Wₕ − G| ≤ 2 D g (a+1) + 2 m exp(−a) + 2 Σⱼ E |Xⱼ|,       (4)

where j runs from 1 to h. In particular there is no assumption on
how well G itself is classified by block cutoffs.

Fix the fine sample before one thinning. Write f for the fine
timestamps and t for the coarse ones. Consider a promoted x, losing
at f and winning at t. Restore to the coarse sample only the fine
supplier of x, giving s. Necessarily f(x) > t(x), as otherwise
every fine predecessor still precedes x. We have

    t ≤ s ≤ f,     s(x) = f(x),     s(z) ≤ max(t(z), f(x)).

Thus x loses at s, and **all** coarse winners with timestamp above
w(x) ≥ f(x) still win at s. In particular, unless x is terminal
at t it is exposed at s. The same restoration works simultaneously
in every incident block. This is the change from the disjoint
[stride argument](PACKET_FLIP.md), which bounds changes of counts
within packets rather than promotions themselves.

For fixed fine sample and x the supplier is fixed. Each restored
sample has at most two preimages, of equal coin mass. Sum first
over outcomes for that x, then over labels. This gives

    E |Wⱼ − Wⱼ₋₁| ≤ E |Tⱼ| + 2 E |Xⱼ|.

Use (3) at stride 2^j(a+h−j), then sum the two geometric series
and apply the triangle inequality. This proves (4).

### A linear-comparison criterion

Suppose m ≤ dn for fixed d and g ≤ Cn/L. For any fixed ε > 0
there is an expected O_{ε,C,d}(n) comparison procedure returning a
rank-sized set with expected misses at most

    εn + 2 Σⱼ E |Xⱼ|.                                         (5)

Choose a large fixed a, then the largest power of two D ≤ cL
for sufficiently small constant c. Subdivide each block arbitrarily
into pieces of size at most A D for a sufficiently large fixed A.
Use the pieces for **all** definitions, including pools and Xⱼ.
Their number is at most g + m/(AD), so the first two terms of (4)
are at most εn/2. For bounded L where D < 2 use the general solver.

At this denser sample we only need an approximation to Wₕ.
Use [grouped prediction](../general/GROUP_FUTURE.md) to εn/2
wrong bits, adjusting the accuracy by a constant to restore rank
size if necessary. Its comparison bound for u positive keys and
at most n occurrences is O_ε(u H log₂(2Hn/u)). With no positive
keys the entire greedy order is public. Otherwise average by
concavity using E u ≤ n/D, giving O_ε,C,d(n). The pool bill is
linear as well. No exposure statistic has to be computed for (5).

Consequently a linear preparation on every required minor giving
Σⱼ E |Xⱼ| ≤ n/100 with ε = 1/100 would suffice for general exact
expected linearity by [square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors).
Alternatively use (1) at D ≥ L² and seek (D−1) E |J| ≤ n/32.
These are sufficient conditions. We have not proved universal
preparations. In particular a loser may have a later winner in
every public block, even when predicting it by other means is easy.

## Checks

[Lean](../../LinearMatroid/BlockRestore.lean) proves the restoration
alternative from the rank axioms, the empty-gap implication, the
coin arithmetic, the diminishing marginal calculation under the
basis assumptions and the two-rank test. The probability and cost
arguments here are written proofs. The [checker](../../scripts/check_block_restore.py)
exhausts all nested samples of seeded small binary instances and
checks (1) and (2) with integer coin weights at three sampling rates.
