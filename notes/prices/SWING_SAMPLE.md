# How much of a sorted sample can we afford to lose?

**Update.** [Random insertion](SWING_INSERT.md) avoids losing anchors
by deciding whether to keep a label before inserting it.

Take a fixed comparison transcript P and a strict input order extending
it. Suppose [simultaneous switches](../lower-bounds/SWING.md) have size at most k, with
k ≥ 1. On any subset U of n labels flip independent fair coins to
split U into anchors A and outsiders B. Certificates always refer to
the original full matroid, even for a very small U.

**One step.** Suppose a sorted list S ⊆ A is available. For every
fixed ε > 0 and n sufficiently large in terms of k,ε, with O_{k,ε}(n) comparisons we can handle at least

    |S| − εn − Z

outsiders. Each handled outsider is either certified in or out of the
true optimum, or placed in its exact gap in S. Here Z ≥ 0 depends
on the coins and input, with E Z ≤ εn. The same Z works for **all**
choices of S, even after seeing the input and coins. We can also
require that no gap receive more than a constant number of placements,
so all placements can be merged into S in the same budget.

In particular there is no cost for identifying hard labels and no
sparsity restriction on P. This is a transfer from a sorted sublist.
The cost of obtaining that sublist is separate.

## A rule on every tuple

For each (k+1)-subset T choose one label x and one end of the order.
If x occurs at that end among T, either this is impossible or we can
certify its membership. For a comparable pair take the impossible
orientation. Otherwise T is an antichain which cannot switch. If it
is dependent over its predecessors, pick x in a circuit there. When
x is last, all those predecessors and the rest of the circuit precede
it, so x loses. If the late context fails to span T pick x outside
its closure. When x is first it wins. Fix all choices before sampling.

Say R **covers** x outside R if some rule on x and k members of R
names x, regardless of the end. This is direct coverage, with no
iteration of rules.

## A small description of almost all the retained anchors

Inside a fixed block of b labels in the true order write D for its
retained anchors. For any integer m ≥ k we can find R ⊆ D of size
at most m such that the set F consisting of R and all labels in the
block covered by R misses at most kb/(m+1) members of D.

Indeed if |D| ≤ m take R = D. Otherwise draw m+1 members of D uniformly
and hold one uniformly chosen member out. Among the m+1 at most k
are uncovered by the others, since any k+1 uncovered members violate
their own rule. Averaging over the remaining m proves the assertion.
We do not need to find R in the algorithm.

For a fixed seed R the set F is public in the analysis of this block,
independent of the coins. Let X be the maximum of zero and

    |F ∩ A| − |F ∩ B|

over all seeds of size at most m, including seeds outside A. There
are at most (b+1)^m such seeds. For a fixed seed the difference is a
sum of at most b fair signs. Its exponential moment at t > 0 is at
most exp(bt²/2), by the power series for cosh. Bounding the exponential
of the maximum by the sum and applying Jensen gives

    E X ≤ √(2b ln(1+(b+1)^m)).

Consequently for every D simultaneously at least

    |D| − kb/(m+1) − X

outsiders of the block are covered by D. In fact F meets A in at
least |D|−kb/(m+1) labels, and every member of F in B is covered
since R ⊆ D. This uniformity matters when the retained set depends
on how the recursive algorithm behaved.

## Finding those outsiders without knowing the blocks

For x outside A, each rule naming x with k endpoints in S supplies
one of two tests. If x must win when first, compare it against the
earliest endpoint. Take the **latest** such threshold over the rules.
Symmetrically take the **earliest** last endpoint for rules rejecting
x when last. Include impossible orientations with the corresponding
test. A successful test settles x. On failure we learn a lower or
upper bound on its gap. Ignore missing thresholds.

Probe up to b positions into S from each failed threshold towards x.
If x was covered within its own block, either it is settled or one
failed threshold is within b positions, since maximising or minimising
can only bring a failed threshold closer. Thus we learn its gap,
possibly an end gap. No comparison with a block boundary is needed.

Partition U for analysis into consecutive blocks of b, with a possible
short final block. In any one gap of S, outsiders covered within their
own block can only be in the blocks touching its two bounding anchors.
For an end gap use its sole bounding anchor. An empty S covers nobody.
Keep at most 2b placements per gap, arbitrarily. This retains at least
as many placements per gap as the covered outsiders requiring one.
Sort the retained placements in each gap.

Choose m so k/(m+1) ≤ ε, then b large enough that the displayed bound
on E X is at most εb/2. For n ≥ b sum X over at most 2n/b blocks
to obtain Z. We require n ≥ b in the statement because sampling alone
can create a large imbalance on very small sets.

## With the full sample we can finish the step

For S = A we can handle **every** outsider in expected O(n log₂(k+1))
additional comparisons, including the merges. Use exponential search
from both failed thresholds in parallel, with binary search inside
the first successful bracket. With no thresholds use ordinary binary
search. For a price block of size t, the expected number of outsiders
uncovered by the anchors of that block is at most k. To see this,
flip just the outsider's own coin. It becomes an anchor uncovered by
all the other anchors of that block. There are at most k such anchors
on any coin outcome, and the flip preserves probability.

Hence the expected number needing to search farther than t positions
is at most min(n,k ceil(n/t)), by partitioning into consecutive blocks
of size t. Sum this estimate for dyadic t ≤ n, charging constant
comparisons per doubling and amortising binary search against the
doublings. This gives the asserted cost. Finally the expected sum of
squared gap occupancies before filtering is O(n). Each pair of labels
at distance j sharing a gap as outsiders requires j+1 consecutive tails,
of probability 2^(−j−1). Even all pairs inside each gap are affordable.

## What recursion would have to supply

Given sorted anchors we can thus keep a sorted list of all the labels
except those whose membership we certified. At the root this suffices
for an exact answer by fixing the certified labels and scanning the
list. A recursive call on A may return a shorter S. The first theorem
still transfers almost one outsider per retained anchor, even if
the missing anchors were chosen adversarially. It does not give a
linear recurrence by itself. When almost all anchors are certified,
recursing on almost all outsiders can make the total recursive size
almost n. An O(n) toll at every such split would be too high.

[Lean](../../LinearMatroid/SwingSample.lean) proves the rule from the rank
condition, both extreme tests and the distance implication when a
threshold is tightened. For distance use consecutive positions in
the induced order on U after interpreting the order tests in the full
instance, or count intervening anchors directly by monotonicity. The
sampling and time bounds are written proofs.

[The finite check](../../scripts/check_swing_sample.py) assigns arbitrary rules to
tuples and enumerates every sample and retained subsample for each
fixture. It checks the seed bound, discrepancy inequality, threshold
locality, capped gap counts and the full-sample expectation.

## Without a uniform switch bound

Keep the rules on nonswitchable tuples only. In any true interval I
write w(I) for the largest subset of I all of whose (k+1)-tuples
are switchable, allowing sets of size at most k. With the full sample
the additional expected cost is at most a constant times

    n + Σ_{dyadic t ≤ n} Σ_{blocks I of length t} w(I),

including the short last block. Indeed the same coin flip now leaves
at most w(I) uncovered anchors in I. The algorithm is unchanged and
does not know any of the blocks. For example w(I) ≤ C |I|^α with
α < 1 gives linear expected cost. This version needs the bound only on
the actual order and charges neither for describing it nor for learning
the interval boundaries.

There is also a density version of the adaptive result. Suppose that
in the partition into true blocks of some sufficiently large constant
size b the sum of w(I) is at most ηn. In the seed proof, for |D| > m,
the expected omissions are at most |D|w(I)/(m+1). Thus the additive
loss apart from discrepancy is at most bηn/(m+1). One can sharpen the
discrepancy estimate by counting at most (eb/m)^m seeds for m ≤ b,
using the binomial expansion at m/b. For any desired ε choose m/b
a sufficiently small positive constant to make the expected total
discrepancy at most εn, then η sufficiently small to make the
omissions at most εn. This requires control at only **one scale**.
The hypothesis is on the true blocks before drawing the sample.
