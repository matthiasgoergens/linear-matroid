# Matching the layout lower bound for actual membership error

[An arbitrary reference basis](PORT_FIT.md) gives a general construction
matching the layout bound when the optimum is supplied.

The [binary sorting obstruction](PORT_SORTING.md) costs
Ω(n log₂(n/(D+1))) comparisons to prepare a one-bit tree relaxation
missing at most D winners, for D = o(n). Here is a matching upper bound
on that input family. We can confine the errors to two end buckets,
even though the algorithm never sorts inside any bucket.

First we identify exactly what a path layout computes on an arbitrary
matroid. This also connects one-bit layouts to the two-sided offline heap.

## The path relaxation is a chain of quotas

Put labels in order on a path, one per vertex, with each label moved
onto a pendant leaf. For any matroid M of rank r, the bases of the
[one-bit relaxation](PORT_CLOSURE.md) N are exactly the size-r sets F
that contain all coloops, omit all loops and satisfy

    r − r_M(E − I) ≤ |F ∩ I| ≤ r_M(I)

for every path prefix I. Equivalently impose upper ranks on both prefixes
and suffixes. The labelled path alone suffices, with no need to choose
vertex tables. These quotas admit the linear [two-sided selection](../heaps/TWOPATH.md)
algorithm after fixing loops and coloops.

Necessity follows because the relaxation agrees on both shores of
each cut. Set bits on the side inside the query to one, on the outside
to zero and the cut bit to zero. The inside endpoint evaluates the
queried shore and the other inside vertices evaluate full rank, cancelled
by the inside edge deductions. Dominance gives equality. Pendant cuts
also enforce the loop and coloop tests.

For sufficiency evaluate the relaxed rank on F. At each pendant edge
we can set its bit to the actual membership bit x without increasing
cost. When x = 1 the cost at the leaf can pay for inserting the label
into the path vertex by submodularity. When x = 0 the label is not a
coloop, so removing it from the vertex loses no pendant credit.

At a path vertex let a be the number selected strictly earlier and let
l,h be the left and right bits, using zero beyond the ends. Write c
for the rank evaluated at the vertex. The following are lower bounds.

| l | h | lower bound for c | reason |
|---|---|---|---|
| 0 | 0 | x | no selected loop |
| 1 | 0 | a+x | prefix quota, ending just before the vertex if x = 0 |
| 0 | 1 | r−a | suffix quota, starting just after the vertex if x = 0 |
| 1 | 1 | r | no omitted coloop |

In each case c − hr ≥ x + la − h(a+x). Sum over the path. The last
two terms cancel between neighbours, leaving at least |F|. Thus F
is a basis. [Lean](../../LinearMatroid/PortSorting.lean) proves this local
inequality and the telescoping argument.

## Shift the losers one bucket earlier

Use the binary construction with A invertible. Recall the columns

          S   B   Y   T
         [I   0   A   0 ]
         [0   I   I   Aᵀ].

The input reads S, then pairs b_i,y_i in a hidden permutation, then
T. Group indices in consecutive buckets of D pairs by multiselection
on the b's. First suppose D divides m and 1 ≤ D ≤ m/2. Write B_j and
Y_j for the two halves of bucket j. The layout order for four buckets
is

    S | Y₂ B₁ Y₁ | Y₃ B₂ | Y₄ B₃ | B₄ | T.

Orders within the displayed sets are arbitrary. The proposed basis is

    F = S ∪ Y₁ ∪ (B minus the last bucket).

It satisfies all path quotas. After S, each distinct index seen adds one
to prefix rank. In the first group Y₂ creates D units of room, B₁
pays for itself and Y₁ uses the room. Each next group adds D fresh
indices via Y and consumes the room via B. The final B group has no
selections. All middle suffixes contain T of rank m, enough to support
every choice after S. Suffixes starting within S contain B and Y which
together span, and within T nothing is selected. There are no loops or
coloops. So F is feasible in N.

Now run greedy in **true price order**. Every proposed choice succeeds
by independence if all previous decisions agreed. In the second bucket
each Y₂ is blocked by the tight first group together with S, since
all its proposed choices have already arrived. Likewise each Y_j for
j ≥ 3 is blocked by the tight layout prefix through B_{j−1}. All final
B's and T arrive after the full basis has been taken. This proves
agreement by induction. Exactly D true winners are missed.

For unequal sizes keep the first and last buckets of size D and cut
the middle into buckets of size at most D. Number indices by bucket
order, arbitrarily inside each bucket. Use the first D labels of Y
after Y₁ as the opening buffer, then B₁,Y₁. For each middle bucket
of size h append the next h unused Y's in this numbering followed by
its B's. Finish with the last B bucket and T. After processing j indices
through a bucket boundary, the first j+D indices have appeared. The
layout prefix is tight and contains all Y's of the next bucket. Thus
the same proof works. For D = 0 sort outright.

The cost is O(n(1+log₂(n/(D+1)))) comparisons. This matches the lower
bound for this distribution. The construction uses the public identities
of the winners and their partners. It does not give this tradeoff on
arbitrary matroids.

[Direct rank checks](../../scripts/check_port_sorting.py) minimise over the path and
pendant bits on 952 price prefixes, including uneven buckets. They use an
invertible triangular A, as the upper bound needs only invertibility.
The scheduling of the buckets and the matroid reduction are paper proofs.
