# Fitting a relaxation on arbitrary comparison transcripts

The [path formula](../structure/PORT_FIT.md) uses a reference basis and ordered
buckets. Allow arbitrary partial orders P and an arbitrary auxiliary
matroid R on the labels of M. Minimise with strict keys. For an order
π write G(N,π) for the greedy winners of N. Let

    d = max over ideals I of P of [r_M(I) − r_R(I)].

**Theorem.** Over all matroid relaxations N of M (same total rank,
pointwise larger or equal rank), we have

    min_N max_{π extending P} |G(N,π) − G(R,π)| = d.

An optimal N is computable from unweighted data alone. On a compatible
order it takes just an R solve and two ordinary selections. R may have
any rank. We pay only for comparisons.

For the lower bound, an ideal attaining d can be the first segment of
a compatible order. Already on it N takes at least d more labels than
R. The upper bound constructs N so that on every ideal I,

    r_N(I) = min(r_M(E), |I|, r_R(I)+d).                    (1)

Scan the order. Keep the R winners and also the first d R rejections.
Stop as soon as r_M(E) labels have been taken. The count at every
prefix is exactly (1), so these are the N winners. Without a sorted
list, select up to d cheapest rejected labels and then the cheapest
r_M(E) labels of their union with the R winners.

For a target set T, let R be free outside T and loops on T. The result
minimises the worst number of T labels selected. The exact value is
the maximum of r_M(I)−|I minus T|. The special choice T = E minus
a reference basis recovers the same minimax value as for paths on
ordered buckets. The [path construction](../structure/PORT_FIT.md) additionally
makes N a prescribed form of tree relaxation.

## Construction and maximality

Let J be the [ideal extension](IDEAL_PAIRS.md) of R,

    r_J(S) = min over ideals I of [r_R(I) + |S minus I|].

It is a matroid, agrees with R on ideals and satisfies r_M(S) ≤
r_J(S)+d by the unit rank increments of M. Adjoin d units of
independence by union with a uniform rank-d matroid (cap d at the
ground size), then truncate to r_M(E). In symbols,

    r_N(S) = min(r_M(E), |S|, r_J(S)+d).

Indeed a set can use a J basis of its restriction plus up to d
remaining elements. This proves domination of M and (1), including
the total rank condition. For any other minimax-optimal relaxation L,
every ideal I must satisfy r_L(I) ≤ r_R(I)+d by the prefix argument.
Applying unit increments and minimising over I gives r_L ≤ r_N on
**all** subsets. The construction is the unique pointwise largest
minimiser. [Lean](../../LinearMatroid/IdealLift.lean) proves existence,
domination and (1) directly by extending the capped function on
ideals. The minimax and maximality deductions are written proofs.

## Matching interpretation

In the target-set case, give each label outside T one slot. A label
x may use the slot of b if b = x or the transcript says b precedes x.
Give d additional slots to everyone and cap the total at r_M(E).
This is exactly N. Before the extra slots, the maximum matching size
on S is the minimum of |S minus U| plus the neighbourhood size of U
over U contained in S, by Hall's theorem. The neighbourhood is the
non-target part of the downward closure of U. Replacing U by all
of S in that closure cannot hurt. Conversely for each ideal I take
U = S ∩ I. This gives the formula for J.

Thus d is also the least number of universal slots allowing every
M basis to be assigned. Necessity follows by extending an independent
set of size r_M(I) inside a maximising ideal to a basis of M. All
its members inside I must use slots inside I or universal slots.

## Scope

This fits the relaxation to the auxiliary solver. Small d does not
make the auxiliary answer accurate for M. A sequence of parallel
pairs with the reference basis consistently choosing the worse
member has d = 1 in the known order and misses every winner.
The opposite one-sided error
differs by the fixed rank difference r_R(E)−r_M(E), so the same
relaxation minimises both and the worst symmetric difference.
