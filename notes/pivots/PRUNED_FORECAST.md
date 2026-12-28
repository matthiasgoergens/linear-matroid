# Stop forecasting a block as soon as it finishes

The [reverse forecast](REVERSE_FORECAST.md) charged a block at
every remaining depth even if we never wanted to split it again.
We can stop different blocks at different times. The price in this
argument is information about **depths**, without the addresses.

## Bound

Put the true order into a plane full binary tree with nonempty
consecutive blocks at the leaves, left to right. For every node I
contract the cheaper labels and restrict to I. Let h(I) be the mean
distance of a fair subset to the closest basis of this minor.
Write j(x) for the depth of x's leaf and n_j for the counts at each
depth. There is a single public subprobability distribution on
ordered partitions depending only on the labelled matroid. The
negative binary log of the mass of this partition is at most

    O(n + log₂(n! / ∏_j n_j!) + Σ_{internal I} h(I)).             (1)

The middle term is at most n times the entropy of the depth of a
uniform label. Any public conditional code for the depth vector
given the tree can replace it. In particular, a constant number of
different depths costs O(n), no matter how far apart they are.

For sorting, use singleton leaves and weighted insertion as in the
reverse forecast. For a known family of forbidden sets of size
2 through q, take any tree whose leaves contain no forbidden set.
[Run advice](../boundaries/RUN_ADVICE.md) finds **some** certified consecutive
partition avoiding them in expected comparisons bounded by (1)
plus O(qn). This applies to cross-clone pairs and to cliques of
possible exchanges after preliminary comparisons. In either case
we can then optimise in O(qn) additional comparisons. The bound
can use the best such tree for each input. It does not give exact
recovery of arbitrary hidden cuts from their mass alone.

## A mask which stops paying

At depth d take the frontier of nodes at depth d and leaves which
stopped strictly earlier. Call labels of depth at least d active.
Put

    H_d = Σ_{I at exactly depth d} h(I),     c_d = floor(4 H_d).

Crucially the earlier leaves contribute **zero**. We explain how.

Spend n bits on a set G consisting of a basis in every leaf slice.
One can take the true greedy basis. On stopped leaves set the mask
equal to G. Use independent fair coins on active labels. Scanning
frontier blocks with mask members first gives exactly G on each
stopped leaf. The rank test there contracts the full earlier prefix
regardless of how those earlier blocks were scanned. On active
blocks the expected discrepancy is h(I) as usual.

Fix a remaining set T. For each active x in T forecast its frontier
block by the first block where it is spanned by the masked labels
outside T together with the other members of T through that block.
Clip to the last block if necessary. The
[simultaneous charge](REVERSE_FORECAST.md#one-mask-accounts-for-every-possible-last-arrival)
holds for every mask. At each active x the direction of an error
ignores its own fair coin, so half its error probability is charged.
Thus the expected number wrong among active members of T is at
most 2 H_d. We never need a fair coin on an earlier leaf.

## Who arrives last?

Transmit the tree shape in preorder, the depth counts in unary,
the depth assignment by its index among those with the given
counts, G, and the c_d for positive depths in unary. These data
cost at most (1) since there are at most n leaves, height at most
n−1 and the sum of leaf deficits is at most n. For n = 0 return
the empty partition. Invalid messages can abort.

Generate a permutation **backwards**, starting with T the whole
set. At each step choose the greatest positive d for which

    |{x in T : j(x) ≥ d}| > c_d,

or zero if none exists. Pick x uniformly among these active members
of T (everyone at zero), record T,d,x and remove x. The permutation
is random given the header and costs no message bits. No addresses
are needed yet.

Decode **forwards**, reversing the records. The addresses of T minus
x are now available. Use a fresh outside mask as above, predict the
frontier block, and from its depth-d prefix walk down by fair random
bits until reaching a leaf. Abort on a shallower prediction or a
wrong final depth. At zero simply start at the root.

For the mass calculation test each forecast against the true earlier
addresses while generating the permutation backwards. Conditional on
the preceding backwards history the probability of a correct prefix
is at least 1/2, including at zero. Thus all prefixes pass with
probability at least 2^(−n). On this event, the probability of
drawing the required suffixes is 2^(−Σ_x (j(x)−d(x))), with d(x)
the chosen depth when removing x. Success reproduces the true
addresses inductively.

For each k, the **first** backwards step paying a suffix bit at k
has d(x) < k ≤ j(x). At this moment at most c_k remaining labels
reach k, by maximality of d(x). Only those labels can ever pay at
k. Summing gives

    Σ_x (j(x)−d(x)) ≤ Σ_{k>0} c_k.

No monotonicity of H_d is required. Drawing the header from fair
bits and combining these bounds proves (1). This is a counting
argument. The comparison algorithm receives none of the header,
including G.

## Where this helps

Take a root with a left leaf of m loops and a right subtree on
m = 2^k labels in the alternating nested example of
[the fixed-depth bound](REVERSE_FORECAST.md#a-gap-between-the-two-estimates).
Split the right subtree evenly down to singletons. The right nodes
of size s have h = O(√s), so their total is O(m). There are just
two depths. Forbid pairs of right labels and pairs across the two
sides. The new bound gives linear expected comparisons. Padding the
left leaf to depth k+1 and charging the full frontier every time
would count its m/2 deficit k+1 times. This separates the accounting
rules only, since the loops in this example are easy to recognise.

More generally one can pad selected leaves with unary paths to
coarsen the depth information, charging their deficits at each
extra level. The same proof works with a known padded shape, using
a deterministic step on unary paths. For example round depths up
to the next multiple of b given the original binary tree, costing
at most (b−1)n extra deficit. [Alternating end peels](ALTERNATING_PEEL.md)
show that removing the depth term from (1) is impossible in general,
even for finding any consecutive clone-pure blocks on a connected
laminar matroid with a fixed optimum.

## Checks

[PrunedForecast.lean](../../LinearMatroid/PrunedForecast.lean) checks the
simultaneous charge given agreement on stopped labels and the
whole suffix budget given the threshold condition. The choice of
masks, averaging, message mass and conversion to comparisons are
written proofs. Run `python3 -B scripts/check_pruned_forecast.py` for an
exact rational check of the conditional decoder mass after the
header on small trees. The nine-label example actually skips
depth one and forecasts at depth two.
