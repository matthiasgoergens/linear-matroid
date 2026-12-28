# One chain for every interval

[Local prices](PRICE_BRIDGE.md) allow arbitrarily scrambled weights
on both sides of a nested exchange matching. One deterministic
transcript serves monotone price assignments on every interval.

Fix any public layout of n labels. Deterministic Oε(n) comparisons
produce, for **every** nonempty layout interval I, a certified sorted
list C(I) inside I. Simultaneously in every compatible order,

* C(I) misses fewer than ε|I| members of **each** increasing or
  decreasing subsequence in I.
* Thus for a shuffle of k such subsequences inside I, deleting fewer
  than kε|I| members leaves the entire shuffle sorted in the transcript.
  The shuffle itself can be arbitrary.

Lists may share labels. There is no charge for writing the lists,
which are represented by one integer per label and a linear extension.
The local scale of the error matters even if almost all labels lie
outside I. For matroids we can go further. **Only one endpoint of
each exchange needs to be on a list**, and the partner can be anywhere
in the same interval. See the matching theorem below.

## Sweep a fixed comparison order

Start with any known partial order P. Use its transitive closure.
Take an integer d ≥ 1. Process all nonempty intervals J in decreasing
length s with arbitrary tie breaks. In J repeatedly peel a P-chain of
at least s/d still unpeeled labels until there is none. Give its labels
stamp s. Singleton intervals ensure all labels get a stamp.

At each peel make the fresh chain comparable with all earlier peeled
labels in J padded by s on each side. To do this maintain

    x and y are comparable whenever their distance is
    strictly below both stamps.

Unpeeled stamps are zero. The padded interval consists of at most
three chunks of length at most s. The old labels in each chunk
are already a chain by the invariant, since their stamps are at
least s. Merge those three lists and the fresh chain. Every newly
required pair participates, so the invariant persists. Each merge
costs O(s) comparisons. Over the sweep Σ s ≤ dn by disjointness
of the fresh chains. The procedure also works if later peels exploit
the new comparisons.

Define C(I) by taking labels in I stamped at least |I|. It is sorted
by the invariant. Every original P-chain in I misses **strictly fewer**
than |I|/d labels in C(I), since the absent members were still unpeeled
at the end of I's turn. This argument applies to every interval and
every original chain. Arbitrarily overlapping requests are allowed.

## Obtaining the starting order

Run [deterministic chain joins](CHAIN_JOIN.md), keeping the transcript
at all nodes. For I of length m take the least power s of two at
least m. I meets at most two aligned blocks of size s. Restrict a
monotone subsequence to these blocks. Within either block of size s
the proof there loses at most

    2s Σ_{h>H} 1/h² + s Σ_{h>H} h⁴/2ʰ

labels because every node sees at most one switch. It gives a
certified chain *in each block* after these losses. Only the members
in I matter. They are P-chains in I, so the sweep loses less than
2m/d more in total. Since s < 2m, choose H and d sufficiently large
depending only on ε. All these statements concern a fixed transcript,
so the adversary can choose the interval, compatible order and subsequence
afterwards. More generally, if the switch cost inside these two blocks
is at most Dm, replace the second loss summed over both by Dm/H.
This permits many changes of direction with a fixed larger cutoff.

## For an arbitrary matroid one side suffices

Fix a matroid before probing. Use any constant ε > 0. After the
construction above, spend Oε(n) additional deterministic comparisons.
For each compatible order with optimum G, there exists a **single**
exceptional set Z of at most εn labels such that

    every feasible exchange at G with one endpoint in C(I)
    and the other in I is certified, unless it touches Z.

This holds for all intervals at once. At a peel of J supply the fresh
chain as a sorted row for each other target in padded J. There are at
most 3dn rows overall. Apply the [forecast search](../prices/CHAIN_PROBE.md)
once to all rows with all bases as records and budget
b ≥ (3d+1)/ε. At most (3dn+n)/b rows remain unresolved for G.
Take their targets as Z. In a resolved row the first exchange partner
of a winning target or the last partner of a losing target certifies
every relevant direction by transitivity. Partners in the same fresh
chain are already comparable. Finally if x belongs to C(I), its peel
interval J meets I at x and has size at least |I|. Thus padded J
contains all of I. This proves the claim. In particular the algorithm
does not need the layout to encode the partner's position within I.

The exceptional set can depend on G. We do not get the identities of
the globally certified labels from this statement alone.

### Matching theorem

Compare any two compatible orders. Take any matching of exchanges
feasible at the first optimum and reversed by the second order.
Partition any of these edges into groups, giving each group a layout
interval I containing both ends of each of its edges. Choose one
endpoint per edge. Suppose the chosen endpoints in group i are a
shuffle of k_i monotone subsequences in the first order. Then

    number of grouped edges ≤ ε(n + Σ_i k_i |I_i|).

Indeed at most εn edges touch Z. Every other chosen endpoint must be
absent from its interval list. Sum the local misses. Intervals need
not be disjoint, and the grouping and endpoint choices can be made
in hindsight. The same bound holds with the local switch condition
above and the corresponding larger comparison constant.

Consequently a sufficient condition for expected linear optimisation
on a class is the following. On each minor, after any allowed linear
preparation, have a layout such that any two remaining orders differing
by more than n/96 winners admit a feasible inversion matching with at
least αn edges groupable at total cost Σ k_i |I_i| ≤ Bn, for fixed
positive α and B. Take ε < α/(1+B). Now the optimum of any completion
predicts within n/96 misses. Apply [exact repair](../repair/PREDICT.md), using
reversal and complement for dual calls. No general guarantee of such
layouts is known.

## Nested exchanges

Consider nested arcs with winners on the left and losers on the right.
Suppose each outer loser is dearer than every inner winner. This holds
for interval upper-quota matroids when the arcs are feasible exchanges
at the true basis. Indeed some tight interval through the loser was
already full of cheaper winners at rejection. Every exchangeable winner
must lie inside it, so it contains all intervening winners.

Give each arc its closed weight interval from winner to loser. If
these intervals have depth k, greedily colour them with k colours by
increasing left weight, reusing any finished colour. In one colour
the intervals are disjoint. The outer interval cannot lie below the
inner one, by the preceding inequality. Hence the winners of that
colour are monotone in layout order. The matching theorem applies at
cost k times the span length. The argument also works with right
winners by reversing the layout, and splitting the two orientations
costs at most a factor two.

In particular the alternating example at the end of
[chain joins](CHAIN_JOIN.md) now costs just one span, even though
its combined order switched sides at every position. Its two halves
are themselves monotone, so even the matroid-independent merge suffices.

### What this still misses

For m² nested jobs on 2m² slots with windows [i,2m²+1−i], divide
the endpoint pairs into m groups of m, from outermost in. In each
group read all left endpoints then all right endpoints. Within each
side read from innermost to outermost. In the second order interchange
the two sides within every group. The first optimum takes every left
endpoint, the second every right endpoint. Only the j outermost jobs can use the j outermost pairs. Selecting one
slot from each such pair is feasible by assigning it to its own job.
At each group the first m choices extend the earlier groups this way,
and the remaining m slots cannot increase rank.

Inversions all cross the centre and stay within a group. Any monotone
subsequence on one side has length at most m because the group order
and the within-group order run in opposite directions. On both sides
combined it has length at most 2m. Except for the innermost half of
the groups, a containing interval costs Ω(m²). In fact after discarding
the innermost α/2 fraction, any grouping of αm² edges still pays
Ω_α(m³) under the monotone criterion. This only limits that criterion.
These inputs are easy by nested quotas, and the example says nothing
against applying extra probes before grouping.

Even the local switch version can fail on the same windows. Randomise
the within-group order independently on each side, retaining these
orders when swapping sides. The optima and the restriction on inversions
are unchanged. With n = 2m², for any fixed β > 0 and K there need
be no list of βn or more labels in true order with switch cost ≤ Kn.

To see this, the number of candidate lists is at most 2^O_K(n).
Send the subset as a mask. At every internal node send the starting
child bit and the switch positions in its restricted word, using
one continuation bit and h position bits per switch plus a stop bit.
This costs O(n + Σ h r_v), and recursively specifies the entire merge.
For a fixed list, let a_j be its counts in the 2m independently
permuted groups of m labels each (one group per side). The probability
of agreement is at most 1/Π a_j!. At least βn/2 of the listed labels
lie in groups with count at least βm/2. Thus the probability is
2^(−Ω_β(n log m)), and a union bound proves the assertion for large m.

A linear total interval bill for αm² edges would again require a
constant number of lists on the long spans to contain Ω_α(m²) chosen
endpoints, for fixed billing constant. One such list, restricted to
one of the two aligned blocks in the starting-order proof, would
still have linear size. Its switch cost over the entire layout equals
its cost inside that block since higher nodes see only one child.
This contradicts the count. This alternative example limits the
hypothesis before any weight-dependent preparation, even with the
more permissive lists.

## Checks

[LocalPeel.lean](../../LinearMatroid/LocalPeel.lean) verifies padding, the
invariant needed to merge the three old chunks, its preservation, and
the volume charge. [scripts/local_peel.py](../../scripts/local_peel.py) constructs the lists
from an initial partial order with access to a comparator. It uses
expensive unweighted operations. [The checker](../../scripts/check_local_peel.py)
tests the sweep on all transitive closures compatible with the
six-label identity order with seeded layouts, larger samples and
end-to-end interval lists from [chain joins](../../scripts/chain_join.py). It also
checks the order convention for nested jobs by augmenting paths.
The matching and complexity proofs above are mathematical arguments.
