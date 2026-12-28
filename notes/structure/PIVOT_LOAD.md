# Global pivots cannot guarantee a cheap hierarchy

**Theorem.** For arbitrarily large N there is a binary matroid on
N labels with two disjoint bases partitioning the ground, linear
girth and cogirth and λ ≥ Ω(m) on every cut of smaller side m.
An algorithm gets up to c√N global pivots for a sufficiently small
absolute c. It may ask for a label by rank or the rank of a named
label, adaptively. Each answer includes the full sets on either side.
It then chooses **any** reference basis B using only this information,
unweighted structure and coins.

On some fixed order the expected [total cut load](../cuts/CUT_LOAD.md) is
Ω(N log N), even if the hierarchy is chosen optimally with the whole
order revealed **after** B is fixed. In particular one rank pivot
does not remove the [uniform obstruction](../cuts/CUT_LOAD.md#even-the-best-tree-can-be-expensive)
on general matroids.

The oracle models the information in global quantile cells. It
does not include internal traces of selection algorithms, arbitrary
local comparisons, or pivots on arbitrary subsets. This is a lower
bound on a sufficient condition for linear comparisons.

## Construction

Let q grow through multiples of 64. Use q consecutive packets,
each containing q rows and q columns. In basis coordinates [I | A]
the core matrix is block upper triangular with invertible binary
diagonal blocks D of side q. Entries above the blocks may be chosen
arbitrarily. Each packet after contracting earlier packets thus has
representation [I | D]. We require

    removing up to q/16 labels still leaves this packet spanning.

Such a D exists. For a uniform binary square, each nonzero row
vector u has uD uniform. Failure requires a nonzero u for which
(u,uD) has weight at most q/16, by a linear functional vanishing
on the surviving columns. The union bound is at most

    2^(−q) Σ_{j≤q/16} binom(2q,j) ≤ 2^(−q) (32e)^(q/16) = o(1).

Invertibility has probability at least 1/4. One such block can be
reused throughout.

Use the [constant fractional binary padding](BINARY_PADDING.md#exact-optimisation-reduces-to-linear-girth-and-expanding-cuts)
with t=q² and k=ceil(t/16) additional rows and columns. This gives
all the structural guarantees with N=2(t+k). Put padding rows first,
the packets in their given order next, and padding columns last.

## Hide the expensive tails

In each packet independently choose a uniform permutation. Even if
we give the full order of a packet touched by any query, the
untouched packets still have independent uniform orders. Formally
all cross-packet comparisons and the packet of every rank are
public. Each request needs to inspect at most one fresh permutation.
Condition on the full revealed history and the algorithm's coins.

Take c small enough that at most q/8 packets were inspected. Of the
t+k rows of the **chosen** basis B at most 2k are padding labels and
at most 2q(q/8) lie in inspected packets. At least t/2 are therefore
in untouched packets for large q. The expected number of those
labels lying in the final q/32 positions of their packet is at least
t/128. Call them marks.

## Why removing padding labels does not defeat the test

Take d=floor(√q). Require one more property of the padding.
The cheap padding rows and the **first** packet must still span
all of their coordinates after deleting any d labels. For a fixed
deletion of at most d labels, let j ≤ d padding rows be missing.
Quotient out the surviving padding rows. The remaining packet
has at least 2q−d labels and its core projections span q dimensions
by construction. On the kernel of that projection the j missing
coordinates are independent uniform functionals. Indeed each lost
padding coordinate has random bits only on the packet columns,
but projection of the kernel to those columns is injective since
the packet rows are independent. Thus the chance these functionals
fail to span in the required sense is at most

    2^j 2^(−(q−d)) ≤ 2^(2d−q)

by a union bound on nonzero combinations. There are at most
(k+2q+1)^d deletion patterns. Failure is o(1), so this extra
property holds simultaneously with the padding guarantees for
some completion. Fix it before drawing the orders.

Ignore at most 2q marks in the first packet. Every other mark is
robust at scale d. After any d cheaper deletions the initial padding
and first packet still span all their coordinates. Induct through
the earlier packets using their projected spanning property. In
the current packet, even ignoring the entire tail and d further
labels removes at most q/32+d ≤ q/16 for large q. The surviving
predecessors therefore span the mark.

Apply (1) of [load variation](../cuts/LOAD_VARIATION.md) at h=floor(log₂ d).
The expected number of remaining marks is Ω(N) and h=Ω(log N).
Averaging over the orders gives a fixed order with the claimed
expected bound against the randomised algorithm. No choice of tree
can avoid it.

## Varying the number of pivots

More generally take a collection of a packets of 2q labels each and t=aq, with
a,q growing and log t=o(√q). All counts go through with at most
a/8 inspected packets. The padding failure estimate uses just
d log(k+2q+1)=o(q). This gives Ω(N log q) load, so for every
fixed 0 < β < 1 we can even allow N^β pivots and still force
Ω_β(N log N) load by taking a of order t^((1+β)/2).

## What does work here?

Under this distribution the packet order is public. Scan interval
minors and use [order entropy](../entropy/ORDER_ENTROPY.md) separately in each
uniform packet for linear cost in expectation over the input.
Even if the within-packet order is adversarial, one can choose D
above also satisfying the [small nullity bound](../lower-bounds/COVERS.md) on every
q-subset. Indeed the ordinary random q by 2q matrix has this
property with probability tending to one. Conditional on its first
square being invertible, change basis to turn it into [I | D] with
D uniform. This conditioning costs a factor at most four. Thus a
[single local rank pivot](../heaps/UPPER.md#1-a-single-global-weight-pivot)
per packet suffices for expected linear comparisons on every such
order. The cross-packet promise can be checked by adjacent extrema
in linear comparisons, using an exact fallback if it fails.
