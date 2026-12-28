# Uniform first blockers cost a double logarithm

In the [random pivot scan](PIVOT_COVER.md) every victim has a unique
first kept neighbour. Reporting those identities costs Θ(n log log n)
comparisons in worst-case expectation, even with a uniform permutation,
sorted keys and only the row victims requested. The lower bound holds
even to sample the correct marginal law separately for each row, with
arbitrary dependence across reports. The cover itself takes expected
linear comparisons. This separates two tasks on the same scan.

## Upper bound sensitive to the cover

Let k be the minimum active vertex cover size. After computing the
kept set let v be the realised number of victims. Return if v = 0.
Use the [dyadic buckets](TICKET_COVER.md#all-costs-and-recovering-actual-first-pivots)
of the uniform permutation, with positions starting at one.
Take the prefix before the first power of two at least v, clipping
at n. Test all victims against kept neighbours in this prefix. For
hits use the binary search over its buckets. At each depth all
searched intervals are disjoint or equal, so batched extrema cost
expected O(v) per level. For misses simply visit the remaining buckets
in order until answered. Each bucket of size b costs expected O(b+v).
There are at most O(1+log(n/v)) such buckets. Thus the tail costs
O(n) in expectation conditional on the permutation.

In the identified bucket learn every hit against kept neighbours
by sparse correction. The expected total number of hits is at most
3n by the ticket argument, since the victim was live at bucket entry.
This last batch costs expected O(n). Using E v ≤ 2k gives

    O(n + k log₂(2+log₂(2+k)))

expected comparisons. Indeed first bound the logs by those at n,
then absorb the extra term into O(n) if k < √n.

## A fan with a public optimum

Use m rows with starts s_i = 16i for 0 ≤ i < m. Provide 17m keys
in increasing order, indexed from zero. Row i can compare against
all keys from its start onward. Put its threshold immediately after
the first d_i of those keys, independently choosing d_i uniformly
among powers of two from 16 through m. Resolve ties publicly.
The active neighbourhood is exactly [s_i,s_i+d_i).

For a graphic realisation take a path of 17m edges and one spoke
from its initial vertex to the far end of each path edge, allowing
a parallel edge at the beginning. Use the path as reference tree
and the spokes as keys. A path edge at position s_i has precisely
the proposed suffix of exchanges. All other path edges are cheaper
than all keys and have no active neighbours. Both halves are trees.
Indeed the optimum is fixed throughout the family. Contract the cheap
path edges. Spokes now occur in parallel groups, the cheapest spoke
beyond each surviving path edge being the spoke at its start. All
surviving path edges lose on cycles with those cheaper spokes.
The obstruction is purely to the auxiliary reporting task.

## Decode an independent scale per row

Use independent continuous uniform arrival times on [0,1]. Fix a
scale d. For every i overwrite its length with d in a separate
hypothetical scan, using the same tape. In the original scan call
a key lost if it is a victim. Two useful facts are

* The expected number of lost keys is at most m by pivot symmetry.
* At time p, the expected number of lost keys arriving by p is at
  most pm. Conditional on every other arrival and the graph, moving
  a key later can only turn it from kept to lost. Its lost times
  form a suffix, whose intersection with [0,p] has length at most
  p times its length.

Take p = 1/(2d). Ask that exactly one key in the hypothetical
interval arrive by p, that it lie in the last half, and that the
row arrive later. This has probability

    (d/2) p (1−p)^d ≥ 1/8.

If this key was kept in the original scan, it is the first blocker
of the row in the overwritten scan. Until the row arrives the change
does not affect any key's visit. No other neighbour of the row
arrived earlier. Charge failures to original early lost keys. Each
key is in at most d/16 hypothetical windows, so the expected number
of failures summed over i is at most (d/16)pm = m/32.

Consequently at least 3m/32 reports in expectation have offset in
[d/2,d) in their respective modified scans. Each modified scan has
exactly the law conditional on d_i = d. Average over d. The disjoint
offset bands decode the true scale of at least 3m/32 rows in expectation
in the ordinary experiment. The decoder only needs the identity.

There are L = Θ(log m) possible scales. Given the algorithm's random
tape and its comparison transcript, send one correctness bit per row
and the actual scale for each failed guess. This costs at most
m + (29m/32)⌈log₂ L⌉ expected extra bits. The input has entropy
m log₂ L even given the independent tape. Comparison transcripts are
prefix-free for a fixed tape, hence require Ω(m log log m) expected
bits on average and thus on some input. Here k = m by the disjoint
start edges.

## A little freedom is insufficient

Even allowing any of the first fixed q kept neighbours in visit order
on victim rows has the same lower bound. Choose an integer A large
enough that q exp(−A/(2q)) ≤ 1/8. Space starts by an integer c ≥ 8A.
Use lengths d = d₀ B^j ≤ m with d₀ a multiple of 2qc at least 8A
and integer B ≥ 8A. Increase the number of keys to (c+1)m.

By time A/d each of q equal parts of the last half has an arrival
except with probability at most 1/8 in total. The row itself and
the first d/B keys have an early arrival with probability at most
1/8 each (use offsets strictly below d/B, choosing d₀ divisible by B).
Early lost keys spoil at most Am/c ≤ m/8 windows in expectation.
On the remaining successes all first q kept neighbours lie in
[d/B,d) in offset coordinates. The same code works. This argument
concerns a genuine uniform scan coupled to the reports.

[Lean](../../LinearMatroid/UniformBlocker.lean) verifies the overwrite,
monotonicity, prefix overlap and spacing steps. Counting and entropy
are written arguments. [Finite checks](../../scripts/check_uniform_blocker.py)
exercise the coupling and early-loss inequality with overlapping windows.
