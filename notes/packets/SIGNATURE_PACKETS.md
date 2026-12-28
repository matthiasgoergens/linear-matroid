# Many rank functions in nearly linear comparisons

**Update.** [Chain pivots](../boundaries/CHAIN_PIVOTS.md) now give deterministic
O(n (1 + log q)) comparisons under the same hypotheses. The earlier
list construction and the counterexample below remain useful for
comparing approaches.

Fix a partial order P of learned comparisons. For each ideal I write
d(x,I) for the rank increase on adding an available label x. Suppose
we know a colouring with q colours such that simultaneously available
labels of the same colour have the same increment. This property can
also be tested by unweighted search.

**Theorem.** For a matroid on n labels the remaining optimum takes

    O(n (1 + log q + log log(n+2)))

expected additional comparisons, always returning the correct answer.
The expectation is for each fixed strict weight order. The time for
unweighted work may be exponential or worse.

In particular if the target rank is the pointwise minimum of k matroid
ranks, given their k unordered greedy answers the overhead is
O(n (k + log log(n+2))). This applies to three ranks with no bound
on switching. Record the [exchange inequalities](../boundaries/TWO_RANKS.md) of
each answer. On every ideal the rank is the minimum of the k answer
counts. Colour each label by its k membership bits, giving q ≤ 2^k.
The same argument applies to minima of modular counts with offsets
on ideals. Covering the cyclic flats by k laminar families gives such
a rank minimum by the cyclic-flat argument in the two-rank theorem.
For k = 2 the earlier deterministic linear bound is stronger.

## Encoding the exact answer

Let L = max(2, ceil(log₂(n+1))) and b = L⁴. Greedily extract disjoint
monochromatic antichains of **exactly b** labels until none remains.
Call these packets. The following two operations are independent.

* Sort each packet internally in O(n log b) comparisons total. In each
  packet the winners are a prefix by the
  [incomparable pair rule](../boundaries/FRONTIER.md). A loser followed by a winner
  of the same colour would force a comparability.
* The remainder R has width at most q(b−1). Each colour separately
  has width less than b, so by Dilworth it admits a partition into
  fewer than b known chains. Find such partitions by unweighted search.
  Merge all chains by balanced pairwise merges to learn the full order
  on R in O(n(1 + log q + log b)) comparisons.

Now guess one length per packet. For **every** such vector take the
union U of the indicated prefixes. Skip dependent U. Contract U and
greedily scan R in its known order. Keep the lift if it is a basis.
This entire enumeration makes no further comparisons.

The list contains the exact optimum G. For the true length vector we
fixed only true winners, omitted only true losers, and G is feasible
in the resulting face of the basis problem. Uniqueness in the strict
greedy order proves that the scan returns its remaining members.

## Selecting from the list

The number of candidates is at most (b+1)^(n/b). Apply the
[shared sample](../sampling/SHARED_SAMPLE.md) with fresh sampling probability 1/L.
Sorting this one sample costs O(n) expected comparisons. Its minimum
penalty is zero because G is listed. The selected basis has expected
number of misses at most

    2 L² ln(list size) ≤ 2 n ln(b+1) / L².

Finally use [exact repair](../repair/REPAIR.md) with fresh randomness. Its
expected cost is O(n), since multiplying the error bound by
L(1 + log L)² costs O(n (1 + log L)³ / L) = O(n).
No candidate has to be verified separately. Small n and b > n are
harmless since the bound on the number of chains still holds.

## The remaining logarithm

The cost above linear for fixed k comes entirely from acquiring the
local orders used by the list generator. In particular the shared
sample and repair already have a linear budget. Independently, the
[clique algorithm](../boundaries/CLIQUE_PEEL.md) finishes in linear comparisons if
the remaining exchange cliques have bounded size. A weak point of the
packet algorithm is sorting every packet for all guesses when the
winning guess only needs a single threshold. No general linear method
for implementing these simultaneous guesses has been established.

[Frontier.ordered](../../LinearMatroid/Frontier.lean) proves the structural
fact about each packet. [The small-instance test](../../scripts/check_clique_peel.py)
uses packet sizes two through four and even allows pairs of different
colours if they have equal increments whenever available together.
It checks that the enumerated list contains G. The probabilistic and
asymptotic bounds above are mathematical deductions from the linked
results. The test does not measure them.

## Why the packet counts cannot simply be treated as clone counts

Consider a parallel pair a,c in direct sum with a triangle b,d,e
in which f is added parallel to b. Require a before c, both c and b
before d, and b before e before f. On ideals the rank is

    min(3, 1 + |I ∩ {a,c,e}|, |I − {c}|).

Indeed on ideals the actual rank is the indicator of a plus the
indicator of b plus the indicator of at least one of d,e. If d is
present then a,b,c are present and all three terms are at least
three. Without d, c requires a and f requires b,e. When f is absent
the last term is exact, and when f is present either a is present
and the root is exact or a,c are absent and the middle term is exact.

The pairs {a,e} and {d,f} are monochromatic antichains for these
three terms. In alphabetical order greedy picks a,b,d. Guessing the
correct length one in each packet but taking the opposite labels
would give b,e,f. Even the ideal {b,e,f} rejects that assignment by
rank. Consequently one cannot replace unknown packet prefixes by
arbitrary representatives of the right cardinality and then apply
the exact-list argument. This example concerns modular terms on ideals.
