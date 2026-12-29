# Locate unresolved exchanges in small public blocks

[Star gaps](STAR_GAPS.md) extends the parameter bound to repeated circuits of any fixed size.

[Combining gap blocks with adaptive balls](../adaptive-tests/ASSIGNMENT_REGIONS.md)
gives exact linear comparisons for trees of dense assignment regions.

The [sparse price chains](SPARSE_SCOPES.md) were designed to help a
tree find a fixed matching. Here we ask for a public partition, with
a guarantee for **every matching chosen after the comparisons**.
Two final comparisons per label suffice to pin the important slots.
An interval argument lets us throw away oversized blocks.

## The comparison lemma

Partition m labels into public groups. Give a menu with at most
2^(Cm) entries, each specifying one bipartite graph of directed
requests per group. A request x → y asks for x cheaper than y.
The two sides are disjoint and can vary by entry. Assume each graph
has induced matching number at most t ≥ 1. Fix a strict order and
**one** entry true in that order before the coins are drawn. We need
not know the entry. For fixed ε > 0 there is a procedure costing
expected O_{C,ε}(m) comparisons which returns public disjoint blocks
of size O_{C,ε}(t⁴) inside the groups. Singletons complete the partition.

The requests in that entry still uncertified between blocks have a
vertex cover of expected size at most εm. The cover can be hidden.
The expectation holds separately for each fixed true entry, including
one selected as a function of the input order. We make no simultaneous
claim across entries. We do cover the entire residual graph of that
entry, so any later choice of reversed matching loses at most the same
number of pairs.

### 1. Sample and make a chain per group

Take a small constant η ≤ min(ε/6,1/10). Sample each label
independently with probability p = 1/(⌈1/η⌉·t²). Write s for the sample size. Run the
[joint price search](SCOPE_PRICES.md#shared-mask-separate-chains)
on the sampled induced graphs, one sorted chain per group. The joint
code length is O(Cm+s log₂(2+t)), including tree shapes and masks.
Indeed specify the entry once, then give local prices by the
[induced matching code](../prices/PRICE_CHAIN.md#4-counting-prices-via-a-forbidden-minor).
The sampled sides are known from the entry.

At probe depth b the comparison count is O(bs) and at most
O((Cm+s log₂(2+t))/b) sampled labels are exceptional for the true
entry. On every other sampled edge x → y two distinct chain
members witness x ≤ u < v ≤ y. Use b = ⌈A/p⌉ with A sufficiently
large depending on C and η. Since p log₂(2+t) is bounded, the
expected cost is O(m) and the exception count Z satisfies

    E Z ≤ η p m/64.

In the final cover we may pay for every chain member, at expected
cost at most pm. Keep all sampled labels off the chains in play.

### 2. Pin the slots that can still interact

For a nonchain label let its actual slot count cheaper chain members
in its group. Use the [first-neighbour code](SPARSE_SCOPES.md#3-describe-all-the-slot-bounds-with-a-short-message)
on the true graph restricted to nonchain labels. It gives a price
per endpoint such that on an edge with slots a,b,

    a ≤ source price ≤ target price ≤ b.

For clarity about the cost when t grows, the generator masks take
at most 2m bits even without compression. A chain of length c > 0
uses at most t(c+1) generators, ordered by choosing among at most
t current minima, plus unary slot counts. Empty chains need no
generators. Thus the public log menu size after the first pass is
O((C+1)m + ts log₂(2+t)), of expectation O_C(m).

Use the [sorted row lemma](../prices/CHAIN_PROBE.md#the-row-lemma)
on the two forecasts per label, chain positions price and price+1,
with exterior sentinels. Take depth equal to the ceiling of
(2m + log₂ menu size)/(ηm), skipping empty inputs. This costs
expected O(m) comparisons, leaving at most ηm exceptional labels.
No roles or prices have to be revealed.

Now for **every** nonchain label compute its tightest certified
upper and lower slot bounds from the transcript. At an upper bound
u test whether its slot is strictly below u, by comparing with
chain member u. At a lower bound l test whether it is strictly
above l, by comparing with member l+1. Skip impossible tests.

For a nonexceptional edge let u be the source's upper bound and l
the target's lower bound before these last tests. Then a ≤ u ≤ l ≤ b.
If another completion can reverse the edge, its slots x,y obey

    x ≤ u ≤ l ≤ y ≤ x.

Thus all four are equal. The two final tests force the actual
slots and **every completion's slots** to equal this same index.
This is stronger than knowing that the true endpoints are in one
gap. Group labels with publicly determined slots by chain and slot.
Every remaining uncertified request lies inside one such bucket.

### 3. Bound the cost of discarding large buckets

Write h for the maximum matching size of the true graph in an
actual open chain gap, including exterior gaps. We need to charge
h even though the chain was selected using the sample.

Before sampling, for each starting position in each group's true
order and each integer j ≥ k, fix the **shortest interval from that
start admitting a j-matching** and fix one such matching. Skip
nonexistent intervals. Put k = ⌈A'/p²⌉ for a sufficiently large
constant A'. In particular pk ≥ 4t.

For any one test, with probability at least 1−2 exp(−pj/256) the
sampled endpoints of its matching support an ordinary matching of
at least pj/64 edges, allowing all chords in the graph. Here is the
[link argument](SPARSE_SCOPES.md#2-why-the-gaps-are-safe). At least
pj/2 pairs have a sampled endpoint except with probability exp(−pj/8).
Retain one sampled side uniformly on each such pair. Conditional
on the active indices these choices are independent fair coins.
Join indices having any cross edge. A maximal matching of indices
leaves at most t unmatched by the induced matching bound, hence has
size at least a quarter of the active count. On each link one fixed
cross edge survives independently with probability 1/4. The binomial
lower tail gives the claim. The auxiliary coins need not be run.

Charge j for **every** failed test, whether used or not. The expected
total is bounded by

    m Σ_{j≥k} 2j exp(−pj/256) ≤ ηm,

since the sum is O(p⁻² exp(−pk/512)). For a gap with h ≥ k, use
the test at its first position and j = h. The shortest interval
lies inside the gap. If successful its sampled matching must meet
at least ph/64 distinct sampled exceptions, since there is no chain
member inside the gap. Distinct gaps use distinct starts and disjoint
exceptions. Consequently the expected sum of h over such gaps is
at most ηm + 64 E Z/p ≤ 2ηm. This argument needs no fixed choice
of the final matching.

Keep buckets of size at most d k where d = ⌈1/η⌉. Split larger
buckets into singletons. Each discarded bucket lies in an actual
gap of size above d k. Those with h < k cost at most m/d in total.
For each discarded bucket use a minimum vertex cover of its true
internal graph, of size at most h by bipartite matching duality.
Including chain members and probe exceptions gives expected cost
at most 5ηm. This proves the lemma.

## Application to arbitrary matroids

Allow any preliminary transcript. For every candidate basis A,
specify a subgraph of its fundamental exchanges in each public
group. Suppose the true optimum G has all its still uncertified
exchanges in the specified graphs except for edges covered by z
labels. Only its graphs need have induced matching number ≤ t,
since other entries can be filtered out by free search. We minimise,
breaking ties publicly.

**In expected linear additional comparisons we obtain public
ordinary minors on disjoint blocks of size O_ε(t⁴), with answers
whose union misses at most z+εm true winners in expectation.**
Indeed use one entry per basis. After the lemma search all bases
for one minimising the cover size of all its crossing exchanges
not certified in the desired direction. Include even known backward
edges in that search. The true basis bounds the minimum. Project
the found basis onto each block by contracting the basis outside
and restricting to the block. The [improving cut theorem](../exchanges/IMPROVING_CUTS.md)
gives precisely this error guarantee. The union has the right
cardinality, though it can be dependent. No chosen basis needs
to be near optimal. Solving the minors costs extra.

For example if the matroid excludes t+1 disjoint parallel pairs as
a minor, every fundamental graph has induced matching size at most
t by contraction and restriction. Use one group and z = 0. Solving
the small blocks by [future splits](FUTURE_TREES.md) and applying
[fresh repair](../repair/PREDICT.md) gives expected

    O(n H(t) log₂(2H(t))) comparisons,   H(t) = 1+log* t.

This replaces n by the excluded matching parameter inside the
general rate. More broadly suppose on m live labels of every dual
minor of an n-label input we can prepare such groups in expected
O(m (n/m)^α) comparisons, E z ≤ c_α m, and

    H(t) log₂(2H(t)) = O((n/m)^α),      0 ≤ α < 1.

Then exact optimisation costs expected O(n) for a sufficiently
small constant c_α > 0. Use
[the four corners](../repair/SQUARE_REPAIR.md#four-corners) with
a constant sampling rate p so small that 4^α(4p)^(1−α) < 1.
Take c_α = ε = p²/4. The expected symmetric difference is at
most p²m. The child volume bound 2pm + 2 E|error|/p gives 4pm.
Concavity now gives geometric contraction in the potential
n^α m^(1−α).

There is no general bound of this kind on t. Taking t=m merely
recovers the general rate. For symmetric exchanges the public
blocks can also be combined with a separate sparse comparison graph.

## Scope of checks

[Lean](../../LinearMatroid/GapLocalization.lean) checks the two-probe
implication for all completions, interval containment, and the
large-gap sum from per-gap charges. [The executable test](../../scripts/check_gap_localization.py)
checks the deterministic interval accounting. The sampling tail,
menu construction and matroid reductions are written proofs.
