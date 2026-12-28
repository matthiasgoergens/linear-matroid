# Two forests with arbitrary known predecessors

Here is a way of changing coordinates during a greedy scan without
learning the order of that scan. Relative to a fixed basis, a column
can start with arbitrarily many nonzeros. We get to subtract **any
known earlier columns** before checking whether only two entries
remain. The same algorithm works for abstract matroids.

[Two copies](../projections/PREFIX_ROWS.md) allow **unknown** cheaper prefixes
when both polarities have two-endpoint explanations.

## The theorem

Work with strict priorities, cheap first. Fix a matroid M of rank r,
a set R of rows, and for each label x a set D(x) certified cheaper
than x. These can come from any comparison preparation, including
transitivity. Suppose that for every label there is a set T(x) of
at most two rows such that

    x belongs to cl(D(x) ∪ T(x)).                              (1)

Rows can name themselves. R spans by induction along the true order.
No requirement is imposed on how often a row or predecessor is used.
One can find the sets by unweighted search.

**Two ordinary minimum spanning forest calls** return a set of at
most |R| labels containing the whole minimum basis. If R is a basis
this is the exact answer. For |R| = O(n), this takes expected O(n)
additional comparisons by [graphic optimisation](LABEL_FILTER.md).
No comparisons outside the forest calls are needed.

This extends the [two-endpoint reduction](HIDDEN_FRAME.md). Implicit
predecessors can themselves have two endpoints and depend on other
implicit predecessors, to unbounded depth. In particular one can use
a comparison between two outsiders. Below we also allow dependent
rows and charge for exceptional labels by rank.

## What an edge means

Use the rows as vertices, plus a root *. For each x choose T(x)
inclusion-minimal in (1). If it is empty, discard x. Otherwise draw
an edge labelled x joining its endpoints, using * as the missing
endpoint in the singleton case. Parallel edges are fine.

For a set Y say a vertex is grounded if it is * or belongs to cl(Y).
For **every** Y containing D(x) we have

1. If both ends are grounded then x belongs to cl(Y).
2. If x belongs to cl(Y) then the two ends have the same ground status.

The first assertion is (1). For the second take a nonroot endpoint
a. Minimality and exchange put a in the closure of D(x), x and the
other endpoint if present. This works separately for each endpoint.
Thus any path whose labels and their predecessor sets lie in Y
equates the status of its ends, also on every superset of Y.

## The algorithm

Find a minimum spanning forest F. Keep all its edges unchanged.
For each remaining edge x with ends a,b find their unique path in F.
Its edges are all cheaper than x by the cycle criterion.

* If the path contains * discard x. Both ends are already grounded
  by the time x arrives.
* Otherwise take U to be the path labels, **all their predecessor
  sets**, and D(x). If U spans x discard it. Otherwise replace x by
  an edge from a to *, choosing either end a by a public rule.

In the latter case U together with a grounds b by the path rule, so
it spans x. Since U alone did not, exchange shows that U together
with x spans a. The replacement therefore obeys **both** edge rules
with U as its predecessor set. All members of U really are cheaper
than x. The path may be known only after the first forest call.
We do not need to determine which other labels precede x.

Return a minimum spanning forest of the resulting graph. Every cycle
in this graph goes through * because all edges avoiding * form a
subforest of F. For a rejected edge its cheaper forest path therefore
grounds both endpoints over the true earlier prefix. The edge rules
show that the label loses. This reasoning allows earlier labels
that were themselves rejected, since the entire earlier prefix is
available in the greedy rank test.

All discards in both passes are thus sound. A forest on |R|+1
vertices has at most |R| edges. This proves the theorem, without
any independence assumption on R.

**Binary shortcut.** If R is a basis in a binary representation,
one forest suffices. For each x subtract a combination of D(x) to
leave the sum of its minimal endpoints (the root contributes zero).
This preserves the span of every prefix by induction. The transformed
columns are exactly a binary incidence matrix with the root row
omitted. For general matroids even two parallel graph edges can be
independent labels, as in a rank-two uniform matroid on four labels.

## A strict gain over using only earlier basis labels

Use r ≥ 4 binary coordinates. Take the r units and all pair sums
yᵢⱼ. For each pair add a label xᵢⱼ equal to yᵢⱼ plus a pair sum
on two other coordinates. The only comparisons given are yᵢⱼ
before xᵢⱼ. Equal vectors can have different priorities.

With the units as rows (1) holds. Yet **no choice of basis** works
uniformly over these extensions if D(x) is restricted to earlier
basis labels. Indeed every unit and every y can come first. In the
chosen coordinates these r(r+1)/2 distinct vectors must therefore
exhaust all nonzero vectors of weight at most two. Every x has
weight greater than two in those coordinates, since in the original
coordinates it differs from all those vectors. Each x may come
immediately after its own y with no other labels earlier. Thus its
own y must be in the basis. There are more such y's than seats.
This separates two sufficient conditions at the given transcript.

## Changing the reference after a partial solve

The first application needs no field. After a comparison transcript
we can search over any basis B, any subset S of its rows and either
polarity. Contract B − S. In that projection of rank s = |S| one
can now **choose a fresh row set R**, keeping all free labels as
candidates. In particular if (1) holds with |R| = s, we get s
certified global winners, regardless of the truth of the provisional
contractions. A projected winner raises rank over a superset of
its actual earlier labels. In the reversed dual this gives losers.

There is more freedom. Use any quotient Q on the ground set of M,
meaning every spanning relation in M persists in Q. Contractions
are included by retaining contracted labels as loops. Write s for
its rank. Every greedy winner in Q wins in M. This last implication
alone suffices, so even a surrogate matroid whose greedy winners
lift on **all extensions of the transcript** is admissible.
Unweighted enumeration can check the condition. In all cases
assume (1) in Q and put e = |R| − s.

**Sufficient condition for arbitrary matroids.** On every recursive
instance of size n, spend O(n) expected comparisons preparing such
a choice with E[s − 3e] ≥ δn for a fixed δ > 0. Then exact
optimisation takes expected O(n) comparisons on every order.

Indeed let W be the output of the two forests and w its size. In
Q restricted to W the full optimum survives. The dual has rank
w − s ≤ e. Take a fair independent sample in this reversed dual,
solve its restriction recursively, then [filter](../sampling/SAMPLE_CUT.md).
Each rejection certifies a winner of Q and therefore a global
decision. At most 2(w − s) labels of W survive in expectation.
Contract certified winners or delete certified losers and recurse
on the remaining original problem. The two recursive sizes sum
in conditional expectation to at most

    w/2 + n − w + 2(w − s) = n − (s − 3(w − s))/2
                           ≤ n − (s − 3e)/2.

Geometric decay of expected total size proves the bound. The
allowed matroids and the corresponding preparation must include
the sampled problems too. No universal preparation is established.

**Hard-prior consequence.** On the [record prior](../entropy/DECISION_PRICE.md)
of rate ρ, after any experiment of expected cost C let Z be the
maximum of s − 35e over all these choices, including either
polarity. Then for an absolute constant K,

    E Z ≤ 2(C + Kn)/ρ.

Choose a maximiser publicly. The zero quotient gives a baseline
of zero. Use a rate 1/18 sample in place of the fair sample.
Its exact solve costs at most 9ρw/18 in expectation by the
record ceiling. The expected number of certifications is at
least w − 18(w − s). Apply the exact decision bound and subtract
the sample cost. This holds for hindsight choices satisfying the
public tests, even when the algorithm cannot recognise the true
basis.

For example, suppose in a projection on s rows the test using
those rows fails on some set H of outsiders. Contract H, keep
all s rows and shrink the endpoint sets to be minimal again.
All old explanations still work because contractions preserve
spanning. The rank loss is h = rank(H) in the projection. Thus
the score is at least s − 36h, independently of the number
of failing labels. Additional explanations may become possible
after contraction. One can search for the cheapest contraction
directly.

## Verification

[Lean](../../LinearMatroid/PredecessorForest.lean) proves the local
edge rules, their composition along paths, the chord replacement,
the final rejection implication from two paths to the root and
the scaled record arithmetic. The forest facts, assembly, binary
shortcut and probabilistic estimates remain written proofs.

The [prototype](../../scripts/predecessor_forest.py) uses a comparison oracle and
the existing graphic solver with direct path scans. The [checker](../../scripts/check_predecessor_forest.py)
compares the containment and size claims with unrestricted greedy.
It includes all four-label binary presentations in dimension two
with spanning row sets of size at least two and all subsets of
forward comparisons in a fixed order, random Vámos and longer
binary tests, and the strict separation example. The tests do not
measure the theoretical comparison cost.

[Support sweeps](../exchanges/SUPPORT_SWEEP.md) allow arbitrary certified predecessors in the treewidth and five-path arguments.

[Pool pivots](POOL_PIVOT.md) combine hidden quotients with certified parents at arbitrary depth.

[Transposed forests](TRANSPOSE_FOREST.md) allow any number of rows per column when each row occurs in at most two nonsingleton supports and the rows form a basis.

[Block elimination](SUPPORT_ELIMINATION.md) allows alternating the two forest solvers with certified boundary supports.
