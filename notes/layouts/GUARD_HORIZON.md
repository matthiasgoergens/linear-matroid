# Stop guarding at the last useful merge

The [local competitor test](LOCAL_GUARD.md) can ignore any row
outside the largest block that will actually be processed. Under
the [shared anchor range bound](SHARED_ANCHOR.md), blocks of size
polynomial in log* n already suffice at the top-level call. This
changes which challengers survive, even at the first merge.

## Regional rule

At a call on m labels keep the offset t from the shared anchor
algorithm. Write L(m) for the [general comparison rate](../general/FLOOD.md)
and take

    h = ceil(log₂ L(m)),

capped at the final available level, numbering from zero after
the offset. Stop at level h and call its blocks regions. At retirement
inside block W of region R test only the exchangeable rows in R − W.
A passing key stays permanently **in R only**. Live keys continue
to compete everywhere. No promotion between regions is needed.

To see this formally take the minor for R that contracts D − R
and retains every challenger, including external ones. Fundamental
supports simply intersect R, by the basis exchange test. Only
challengers in R may become permanent in this minor. Compute the
two bases from the local guard argument in each region. Batch all
regions together at each level. The summed ranks of their starting
row sets are at most m. Each internal live winner counts only once,
all other live wins are charged to external occurrences, and the
number of distinct live keys is unchanged. The same cost and coin
identity hold. A key external to a query can be protected elsewhere
but will then be absent here or blocked by locality.

In fact the lists are pointwise subsets of the old lists through
level h. Compared with the global test, old protected offers outside
R are absent, but these were always spanned by forced or cheaper
rows before reaching their prices. Omitting them does not affect
any greedy increment, even after individual restoration. Inside
R the protected set can only grow.

Use the lists in both polarities and reconstruct through level h.
Certified decisions are valid globally. Solve the remaining ordinary
minor by FLOOD. Its expected cost is O(m) because the expected
unresolved size is O(m/2^h), or zero if we reached the root.
Thus it still suffices that the two expected list lengths total
O(m) on each reference release. At m=n the largest processed block
has size at most 16 L(n)^4. For general m the bound has an extra
factor 16^t. The two training calls and their recursive accounting
are unchanged.

## Effect of a single extra coordinate

Consider the primal side of the extra-row example in
[local guards](LOCAL_GUARD.md), with no preliminary release, at
the top level. For any training sample, at most one region needs
special treatment. In the quotient by the training winners the
coordinate d is either zero or supported within one region.

Indeed the training basis completed by forced rows contains no
copies x, since they are spanned by earlier b rows. If it contains
d the assertion follows immediately. Otherwise project away d.
Each triple must supply at least two basis elements to span its
two private coordinates. Exactly one supplies three, by the total
rank 2N+1. These three sum to d, so modulo the training winners
d is supported on the forced rows of just that triple. Assume h
at least one so the triple stays intact. For h = 0 the starting
rank alone bounds the lists.

Outside that exceptional region the forced rows kill d. Thus
all triple keys there pass their own regional test at retirement
and all copies are blocked on intact blocks, as in the original
example without d. If the row d survives as a challenger it
also vanishes outside the exceptional region. To justify the
support statement for individual triples, in the completed basis
each ordinary triple has two columns independent on its private
coordinates, so every third column is spanned by these and d.
The exceptional triple spans itself.

At each level all pilot wins in the exceptional region total at
most its size 16^h. By the coin identity their external reports
therefore cost O(16^h 2^h) in expectation summed over the levels.
This is O(L(n)^5) and hence O(n). Level zero costs O(n) separately.
Thus the regional primal lists are linear on this family for
every anchor, including when the unique problematic region is
chosen by the anchor. This is a claim about that filter, not
about every recursive release.

## Moving the row closer

There is no uniform linear list bound even here. At level h take
many disjoint aligned regions, each containing its own extra-row
example with k = 16^floor((h−1)/2) and 4k²+1 labels. Pad each copy
to a hierarchy of depth h, using empty children or repeated
partitions where necessary. The last merge joins d to the triples.
One may choose n first and use floor(n/(4k²+1)) such copies,
filling any remainder with loops, then add coarser levels to join
the regions. The resulting n-label problem has h as specified
above. In particular the root cap does not bind for large n.

Within each region the old obstruction now applies through
floor((h−1)/2) levels. Distinct regions contribute additively,
so the expected number of reports is Ω(n h). Yet every block
union at levels 1 through h has range at most the number of copies,
which is O(n/4^h) since k² = Ω(16^h). Above h it is zero.
This satisfies the original range condition with a uniform constant.

The test therefore needs to tolerate **even one nearby exceptional
row per region**. The limitation concerns list output under this
rule and does not exclude linear optimisation on the family.

[Small reference scans](../../scripts/check_local_guard.py) check regional carry,
list containment and the distant-row example as well as the global
variant. The proof here applies the local rank lemmas in each region.

[Delaying rows](ROW_DELAY.md) avoids the need to protect competitors
when their problematic exchanges admit a cheap cover. One delayed
row costs at most one internal certificate at a checkpoint.
