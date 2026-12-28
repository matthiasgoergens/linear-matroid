# Certifying extra losers with correlated samples

[All filter changes](FILTER_CHANGES.md) recover the entire table of
one-bit effects with expected linear overhead at constant sampling rate.

[Transport between designs](PAIR_TRANSPORT.md) quantifies how much
the rule can move and gives certificates common to all completions.

One paid sample solve can be reused to test **every group insertion**
in a family. The payoff is controlled by how much winning *conditional
on being sampled* varies with the sample, even for an exact number of
packets per stratum. This extends [single insertions](MASK_BOUNDARY.md)
and gives a quantitative bonus on top of the
[rank bill](FILTER_COUPLING.md).

Fix any matroid and any strict order, minimising. Write F(S) for the
greedy basis of S. Let every label have sampling probability p in (0,1)
and set

    q_i = Pr[i ∈ F(S) | i ∈ S],   z = Σ q_i = E r(S)/p,
    L = Σ q_i(1−q_i).

Everything here is pointwise in the true order. The algorithm need
not know the q's. It buys F(S) once and uses expected O(n) further
comparisons, with constants depending on the fixed group bounds.

**Stratified theorem.** Partition the labels into packets of bounded
matroid rank. In each stratum of m packets independently choose a
uniform set of exactly pm packets, an integer. Take all labels in
the chosen packets. We certify at least

    n − z + p L² / (2(1−p)z)                                    (1)

global losers in expectation. Packet sizes need not be equal or even
bounded. When z=0 all labels lose. Strata may be arbitrarily large.
This includes sampling one
label per pair and also sampling exactly half of the whole ground.

**Independent packets.** If each packet instead gets its own
independent coin of bias p the guaranteed bonus doubles to

    p L² / ((1−p) z),                                         (2)

taking zero bonus when z=0. Here D in the single-insertion note equals
2L. This improves that note's p² coefficient to p. The same
single-insertion implementation suffices.

**Overlapping groups.** Below we also allow nonmonotone functions of
shared independent seeds. All three statements hold conditional on
any preparatory comparisons used to design the sampler, with fresh
sampling coins.

## The tests

For every packet C get F(S ∪ C). Keep a sampled label precisely if it
won on S. Keep an absent label if it wins on adjoining its packet.
For the fixed-count design, given the packet absent, adjoin it and
remove a uniformly random chosen packet of that stratum. This has
the conditional law given presence. Omitting the removal can only
decrease the win probability. Thus the expected number kept is at
most z. For independent packets equality holds.

Now remove from the kept set every **victim**, a member of F(S)
missing from at least one of the augmented answers. Let V be their
expected distinct count. These removals are new since we initially
kept all of F(S). Every rejection persists globally. Write

    A = E Σ_C |F(S) − F(S ∪ C)| ≤ (1−p)z.

Each ejection costs one entering winner since rank cannot decrease.
The entering winners from C are precisely the absent labels of C
kept by our first test. Their expected total is at most (1−p)z
by the same conditional argument.

All tests together cost expected linear comparisons by
[batch correction](../batches/BATCH_CORRECTION.md). Use F(S) as the prediction
for each of O(n) rows. Each row changes by at most twice the added
rank. This does not require sorting F(S).

## A one-sided inequality for arbitrary product spaces

Let f be any Boolean function of independent variables. At a draw x
write h(x) for the **sum of probabilities** over coordinates j that
redrawing just j takes f from one to zero. In particular h is zero
when f is zero. Then

    Var f ≤ E √h.                                              (3)

No order on the possible values of a coordinate is required. To prove
this, induct on the number of variables. The constant case is immediate.
Fix a value u of the first coordinate, let a be the mean on this slice,
and write h_u for the remaining-coordinate bill. For another value v
write b for its slice mean. For the remaining variables y put

    J_v(y) = 1[f(u,y)=1 and f(v,y)=0].

Then h(u,y) = h_u(y) + E_v J_v(y). By concavity of square root,
the triangle inequality for expectations of vectors
(√h_u(y), J_v(y)), and induction, in that order,

    E_y √h(u,y) ≥ E_v E_y √(h_u(y)+J_v(y)²)
                ≥ E_v √(var(a)² + (E_y J_v(y))²)
                ≥ var(a) + E_v (a−b)₊²,

where var(a)=a(1−a). Indeed E_y J_v ≥ (a−b)₊, and
2 var(a)+(a−b)₊² ≤ 2a−a² ≤ 1, so squaring proves the last step.
Averaging over u now gives (3) by total variance, since the expected
squared positive difference of two iid means is their variance.

## Where the extra certificates come from

For each i generate the conditional sample law given i present from
independent variables. Apply (3) to its win indicator, with h_i the
conditional redraw bill. Let A' be the sum of these expected bills
times p. If every downward redraw is witnessed by an actual group
test at the original sample, Cauchy–Schwarz gives

    p L ≤ Σ_i p E √h_i ≤ √(V A').                              (4)

Indeed the sum of p times the probabilities of positive bills is
at most V. These are separate conditional experiments for analysis.
We count victims from **one** actual sample.

For independent packets fix i's packet on, then redraw a coin of
another packet. The only possible downward change is by adding an
absent packet, with probability p. Hence A' ≤ p A. This gives the
independent claims by (4).

For fixed counts use independent uniform keys on the packets of each
stratum and take the lowest required number. In i's stratum fix its
packet on and reduce both the population and quota by one. Redrawing
one key either changes nothing or replaces one chosen packet by an
absent C. Any loss of i persists if C is just added, as our algorithm
does.

In a residual stratum taking l of M packets, conditional on the
selected set, the sum over key redraws of the probabilities of
bringing in any **particular** absent packet is

    2l/(M+1) ≤ 2p.

Indeed the expected number of changes summed over redraws is
2l(M−l)/(M+1). For a specified key use M+1 iid keys including its
replacement. The choice changes exactly when the lower of their
two ranks is at most l and the higher exceeds l+1. There are
l(M−l) unordered rank pairs of this form. Multiply the probability
by M. Symmetry gives the same sum conditional on any selected set,
shared evenly among its M−l absent packets. Zero quota needs no
redraws. In the conditioned stratum l=pm−1 and M=m−1, and elsewhere
l=pm and M=m. Thus A' ≤ 2p A, proving (1).

## Shared randomness with overlapping groups

Let S be generated from independent seeds. Write C_j for all labels
reading seed j and U_i for the union of C_j over seeds read by i.
Assume O(n) relevant seeds, Σ_j |C_j| ≤ c n and every U_i has
bounded rank. Every C_j then has bounded rank too. Test adjoining
each C_j and each U_i. For absent i use its U_i test. It dominates
a sample conditioned on i present by resampling all seeds read by i
jointly given presence, leaving other seeds unchanged. Hence the
initial expected keep count is at most z as before.

In the conditional product experiment for i treat those jointly
conditioned seeds as one variable. Redrawing it can only add members
of U_i. Every other redraw can only add members of the corresponding
C_j. In either case any loss persists under the full addition.
The bundled variable contributes at most p n to A'. The rest cost
at most Σ_j E|C_j − S| ≤ (1−p)c n, by counting ejected sampled
winners for each j. Hence the bonus is at least

    p² L² / ((p+(1−p)c)n).

For example, on a bounded-degree graph without isolated vertices,
draw independent fair vertex bits and include an edge when its ends
differ. These fair edge bits can obey arbitrarily long cycle parity
constraints. The tests just add stars or unions of two stars.

## Implication for the general problem

At the limiting [paid endpoint](../prediction/PAID_DENSITY.md) use the reversed dual
of rank n/4+o(n), price 1+o(1), and p=1/2. The paid obstruction allows
only o(n) expected net gain. Since n−z ≥ n−2r(E), each of the designs
above must have E L = o(n), by (1) or its variant and Jensen. Average
also over the order and the preparation. For the hidden set
Z = {i : q_i ≥ 1/2}, this forces

    E |F(S) △ (S ∩ Z)| ≤ 2p E L = o(n).

Thus even sampling one per matched pair, choosing fixed counts, or
sampling a random cut after a linear comparison preparation must
give an almost sample-independent membership rule on sampled labels.
Z may depend on the design and order. This is stronger than just
requiring near-full rank. It does not show how to choose a design
with large L or how to learn Z. The universal bound remains open.

## Checks

[GroupVictims.lean](../../LinearMatroid/GroupVictims.lean) checks the
slice inequality, two-slice averaging identity, norm combination,
indicator arithmetic, keep inequality, monotonicity witness and final bonus arithmetic.
The induction over distributions, redraw counting and algorithm
are written arguments. Run `python3 -B scripts/check_group_victims.py` for
exact enumeration on 4,096 ordered binary matrices for each of two
fixed-count packet laws and an overlapping ternary-source law.
