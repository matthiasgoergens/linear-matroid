# Short releases after hidden changes of rank

[Record highs](PROFILE_RECORDS.md) characterise distinct nominations after a hidden release and give a test using the number of bases lost in a price split.

We can dispense with both the auxiliary structure and the prescribed
groups in the [circuit test](CIRCUIT_SPONSOR.md) for a recursive
sufficient condition. The algorithm receives just a reference basis B
of the actual matroid M. The analysis may change the matroid **after
seeing the prices**, even differently for different groups of targets.

## A bounded number of full answers

Minimise with strict prices on n labels. Write F_N(L) for the free
greedy winners in N after contracting B − L, retaining contracted
labels as loops. B need not be a basis in N. Write

    U_h(N) = union of F_N(J) for J ⊆ B of size at most h.

For fixed positive integer h and ε > 0 there is a finite constant
c = c(h,ε). In expected O_{h,ε}(n) comparisons plus ordinary exact
solver calls of total expected size at most εn, we can report actual
winners W satisfying the following inequality on every run.

Take any list of hidden matroids N_i on the labels. Suppose each
has a common quotient Q_i with M such that

    r(N_i) − r(Q_i) ≤ d_i.

Then, simultaneously for all lists,

    |(union_i U_h(N_i)) − W| ≤ c Σ_i d_i.                       (1)

There is no charge for r(M) − r(Q_i), and the list, quotients and
short releases are never supplied. The same statement holds with
any subset of each U_h, for instance targets in one price interval.

**Algorithm.** Run the paid [smooth colour tree](SMOOTH_COLOURS.md#building-the-tree)
to depth **h**, omitting its terminal pair search. Use the proof
there with parameter h+2 and the same volume budget. The fanouts
at the h levels depend only on h and ε. Let c be their product.
Each leaf gives an exact F_M(L) for the cumulative release L along
the path, by taking all gains on that path. Keep their union W.
Every J of size at most h lies in some leaf release, since at every
level one can follow the colour of a still missing row. Empty
residuals can keep their cumulative release. Crucially there are
only c full answers even when the number of different witnesses
is polynomial in n of high degree.

**Transfer.** Fix one N,Q. On each leaf F_Q(L) is contained in
both F_N(L) and F_M(L). Indeed each rank gain in Q is a rank gain
in both on exactly the same predecessor set, including B − L.
Hence the number of proxy winners missed on L is at most

    r(N) − r(Q) − [r_N(B − L) − r_Q(B − L)] ≤ d.

Enlarging a release preserves every free winner in N. Charge each
missed target to a leaf covering its witness and sum. This proves
(1) without a union bound on probabilities or a description of the
hidden choices.

**Why the leaf count occurs.** Take r unit rows, one extra column
equal to their sum, and a private copy of each row. Price the sum
first, then the copies, then the rows. Replace the sum by a loop in
N, a change of rank cost one via contraction of the sum in M.
Every copy has a singleton witness in N. For a partition into c
nonempty leaves each actual leaf returns the sum and all but one
of its own copies. Exactly c desired copies are missed. This shows
sharpness for transfer across a given cover. It is no lower bound
on algorithms that get to choose their own cover.

## A test entirely in M

For each target group choose any context D and any exceptional
labels Z, paying

    b = r_M(D ∪ Z) − r_M(D).

Count x outside D ∪ Z if for some J ⊆ B of size at most h, x is
independent over

    D ∪ ((B − J) − Z) ∪ (P_x − Z),

where P_x is the strict cheaper prefix. Equivalently some cocircuit
through x avoids D and all earlier labels outside Z, and hits at
most h rows outside Z. These are conditions on the actual matroid.
Take N to be M/D with Z replaced by loops and Q to be M/(D ∪ Z),
keeping all labels. Q is a quotient of both with loss at most b
from N. Every counted x lies in U_h(N).

For example, work in any number of hidden price intervals. For each
interval take D to be the retained part of its incoming prefix and
put the omitted part into Z. One may also put troublesome rows or
competitors inside the interval into Z. The bill is the sum of
their ranks over the respective retained contexts. Intervals can
overlap and we count a target only once.

## A matrix test with errors on both sides

Let A represent M with labels as columns. In hindsight take a
matrix T with one row per desired target x, and **any** error matrix
E of rank at most b. Require of row x in

    H = T A + E

that its entry at x is nonzero, every strictly cheaper entry is zero,
and at most h entries on B are nonzero. Rows need not be independent
by assumption. The same error matrix can correct both the zeros on
the cheaper prefix and the sparsity on B. Neither T nor E is given.

Take N represented by H. Project away the column space of E. The
result represents a quotient Q of N losing at most b ranks and is
also a linear image of A. Row x itself separates x from its cheaper
prefix and all rows outside its support on B, so x belongs to U_h(N).
Equation (1) now costs at most cb misses. Different target groups
can even use different representations of M.

For example, put B in identity form. Suppose after a rank-b change
the B columns remain the identity and every column has at most k
nonzeros. In each coordinate take its first nonzero column in price
order. At least |B|/k distinct columns are chosen since every
coordinate occurs. These columns have singleton witnesses. Thus
we get at least |B|/k − c(1,ε)b actual reports, without learning
the sparse matrix. The same argument only needs bounded multiplicity
among those **first** occurrences. Later columns can be dense.

## Consequence for the general problem

Suppose on every two-base problem of size n we can prepare B in
expected linear comparisons with an expected δn distinct targets
in the union above and expected total loss o(n), for some fixed
h and δ > 0. Choose ε = δ/4. For sufficiently large n the expected
number of reports is at least δn/2 by (1), so ordinary call volume
is at most half the expected number of decisions. Sort bounded
instances. The [paid recursion](SMOOTH_COLOURS.md#building-the-tree)
then gives expected linear comparisons on all matroids. Even an
expected loss at most δn/(2c) suffices. The general preparation
remains open. This conclusion needs the hypothesis on all two-base
inputs, including those generated by the paid calls.

[Lean](../../LinearMatroid/LeafProxy.lean) proves the one-leaf rank
difference and the transfer for one proxy on any covering list of
leaves. Summing over proxies, the examples and the algorithmic
reduction are written arguments. Run
`python3 -B scripts/check_leaf_proxy.py` for binary perturbation
checks and the tight partition examples.
