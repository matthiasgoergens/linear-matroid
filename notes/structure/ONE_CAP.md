# One extra quota can encode every matroid

[Approximate rank with a common lift](../projections/QUOTA_FORECAST.md) bounds the number of misses of a two-selection forecast.

[A symmetric rank table on pairs](../sampling/PAIR_KERNEL.md) lets two selections
settle three quarters of the labels. The remaining quarter can carry
an arbitrary balanced matroid. Even on ordinary lifted pairs, choosing
the sample after comparisons can beat every fixed sampling law.

Fix two disjoint bases A and B covering the ground set. Imagine
contracting any subset P of A and asking what is still independent
on B. Allow just two constraints on an incoming set Y.

* At most |A|−|P| labels in total.
* At most h(P) labels from one fixed, known subset U of B.

Even if these rules are exact for **every** P, optimising the
original matroid is equivalent in linear comparison complexity to
optimising arbitrary matroids. This remains true if we also require
the analogous promise in the dual, with B minus U as special set.

The point is the dependence on P. A single value h(P) is a number,
but the function h can encode an arbitrary rank oracle. This is a
boundary for extending [selection after two-row rejections](../projections/CLASS_SELECTION.md).
It leaves the linear comparison conjecture open.

## A construction and its converse

Start with any matroid N of rank s on m old labels A. Set k=m−s.
Add k labels U and s labels V, together forming B. For a query X
write P=X∩A, p=|P|, g=r_N(P), u=|X∩U|, v=|X∩V|. Define

    r_M(X) = min(m, p+u+v, g+v+k).

This is a [Higgs lift](QUOTIENTS.md) followed by truncation.
Extend N by loops U and free labels V. Its rank is g+v and the
difference from free rank is nondecreasing by unit marginals.
Lift towards free rank by k and truncate at m. Both A and B have
rank m. Subtract p to obtain the residual rank on B

    min(m−p, v + min(u, k−p+g)).

Thus h(P)=k−p+g works. In the dual the same construction uses N*
and interchanges U and V, by applying the complement rank formula.

Conversely suppose only the two independence constraints above.
Put k=|U| and N=(M/U)|A. Then s=m−k since A spans. Evaluating the
constraints on all of U shows

    min(k, m−p, h(P)) = r_M(P∪U)−p = k+g−p.

Replacing h by this effective cap preserves every independent
set. Maximising the size of an independent subset of Y now gives
exactly the displayed residual rank. So the construction describes
the entire class, and the dual promise follows automatically.

## Exactly one core optimisation and two selections

Use a strict cheaper-first order with public tie breaking. Find
the optimal basis G of N. Then

1. Keep the k cheapest of (A minus G) together with U, treating
   those two sets as a single pool.
2. Add all of G and V to the survivors. Return the m cheapest.

For every price prefix, G contributes g labels. The final count is

    min(m, g+v + min(k, p−g+u)) = r_M(X).

Consecutive differences give precisely greedy membership. Both
selections take deterministic linear comparisons. The order of A
is never requested. If only prefixes of the actual A order obey
the constraints, the same proof works for that order.

In reverse, put U first, then A in its unknown order, then V.
The output restricted to A is G. Comparisons with added labels
can be simulated for free. This doubles the number of labels.
The argument applies to deterministic and expected bounds alike.

## Finding the two bases without a supplied partition

Here is a recognition criterion using only the unweighted matroid.
Suppose the size is 2m and the rank is m. Consider the family of
nonempty proper cyclic flats, meaning flats that are unions of
circuits. If there are none the matroid is uniform and any split
works. Otherwise form

    I = intersection of these flats,
    J = complement of their union.

**Criterion.** A partition with the one-extra-quota property
exists if and only if

    r_M(I) + r_{M*}(J) ≥ m.

In particular the test uses ranks, since I itself can be dependent.
For example with a single circuit-hyperplane as the only nontrivial
cyclic flat, I is that entire circuit.

For necessity, in the lift formula every nonempty proper cyclic
flat F has rank strictly below both m and |F|. The third term
therefore controls its rank. Adding any missing special label
preserves rank, so flatness forces U inside F. Removing any
ordinary incoming label drops rank, so cyclicity excludes V.
Thus U lies in I and V in J. They are independent and
coindependent respectively, proving the inequality.

For sufficiency choose an independent U in I and a coindependent
V in J with sizes summing to m. The two choices are independent
of each other because I and J are disjoint. Put B=U∪V and let A
be the rest. Write k=|U| and N=(M/U)|A. Since deleting V preserves
rank, N has rank m−k.

To see the rank formula, use the [cyclic flat rank identity](../heaps/ANCHOR_CHAIN.md).
For P contained in A let t be the minimum of r(F)+|P minus F|
over the nonempty proper cyclic flats F. They all contain U and
avoid V. For any query X with old part P we therefore have

    r_M(X)   = min(m, p+u+v, t+v),
    g+k      = r_M(P∪U) = min(m, p+k, t).

Since u≤k, substituting g+k for t in the first line preserves
its value. This is precisely the lift formula and proves that
A and B are bases. The search may cost exponential machine time
but takes no weight comparisons.

More generally this last argument needs no size balance. When
the family is nonempty, take a basis
of I and a dual basis of J (in the respective restrictions).
The two selections still work, leaving one core on exactly

    |E| − r_M(I) − r_{M*}(J)

labels. This is a special case of the [anchor chain](../heaps/ANCHOR_CHAIN.md)
with an explicit maximum number of labels removable by these two
outer sets. It also explains why the padding below is detectable
as soon as unrestricted rank queries are allowed.

## Hiding the core from large families of rank tests

For any n-label input and integer d ≥ 0 we can use 2(n+2d) labels
and ensure the following stronger property. In **both** M and M*,
the answer to a rank query X is the uniform answer min(m, |X|)
whenever any of these four sets has size at most d.

    X∩A,  X∩B,  A minus X,  B minus X.

In particular for d=n each basis has size 3n. Even contracting an
arbitrary subset of either basis and testing up to a third of the
other basis gives exactly the uniform answers. This includes tests
chosen adaptively, with no restriction to weight prefixes.

**Proof.** Use the [free padding construction](../lower-bounds/SHUFFLE_BARRIER.md).
First pad the original rank-r matroid R on E. Add d
contractible labels D and d deletable labels F. Use the same lift
formula with lift index d and truncation rank r+d, now independent
parameters. For a subset of E∪D∪F containing e, a, f labels of
the three types and original rank b, the padded rank is

    g = min(r+d, e+a+f, b+f+d).

Contracting D and deleting F gives R. Take this padded matroid as
N in the outer construction, so p=e+a+f, m=n+2d, s=r+d, k=n+d−r.
Two inequalities do all the work.

* g ≥ min(d,p).
* Either g=s or g+k−p ≥ d. For g=p use k≥d. For g=b+f+d
  use e−b≤n−r and a≤d.

If p≤d then g=p and the special cap is k. If u+v≤d the cap
either accommodates all u labels or g=s and the total cap
already suffices. This proves the first two cases.

The same two inequalities hold for the dual core. On a set of
size p let b now denote the primal core rank of its complement.
The dual rank is p+b−s. For p≤d the second inequality on the
complement forces b=s. For larger p use monotonicity to get rank
at least d. The dual special cap is b, which is at least d unless
the complement has size below d, in which case it is independent
and the dual set spans. Applying the first two cases in the dual
and taking complements finishes the proof.

Use the price order U, D, E, F, V to recover the original answer
on E. All added comparisons have publicly determined outcomes.

## What this rules out

Consider a restricted oracle model where only the four families
of tests above are available and the partition and dimensions are
public. Two rank-one inputs on two labels with different unique
nonloops have identical transcripts even with the full weight
order given, yet require different outputs. In our actual model
arbitrary unweighted queries are free. For example querying
U∪D∪S for S contained in E recovers r_R(S) after subtracting k+d.
So this is **no lower bound on comparisons**. It suggests finding
such mixed sets from the structure before spending comparisons
on the two bases.

[Lean](../../LinearMatroid/OneCap.lean) checks the generic lift and
truncation rank axioms under monotonicity and the quotient gap,
the rank identities, prefix selection arithmetic, dual formula,
padding inequalities, four-case uniformity and the rank arithmetic
for cyclic flats. The finite set
instantiation, converse from independence constraints and algorithm
reductions above are mathematical arguments.
