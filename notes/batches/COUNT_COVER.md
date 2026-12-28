# Distinguish changes of greedy counts without fitting their values

[Two drops](TWO_DROPS.md) suffice for two copies with aligned
transfers. [Weighted selection](SLOPE_GAP.md) gives an unbounded
gap without alignment.

An auxiliary optimisation can tell us everything we need about a
grouped rank even when [signed formulas](SIGNED_SKETCH.md) are
expensive. We give an exact test, an integer optimisation for the
smallest such auxiliary problem and a compression bound using the
sizes of adjacent exchanges. The [heavy key](HEAVY_KEY.md) needs
only linear auxiliary size here, versus quadratic signed cost.

Let f and g be normalised monotone integer submodular functions on
u keys. Think of f as the rank of all occurrences of the indicated
keys in a matroid. Let P be the known comparison order. Write

    f_x(A) = f(A+x) − f(A),       Δ_π f = (f_x(predecessors of x in π))_x.

Here A is a legal context for x if it is an ideal of P, excludes x
and includes all its strict P-predecessors. All orders extend P.
All structural operations, including enumerating such orders, are free.

## The exact price of ambiguity

For each key x the following two maxima are equal:

    max |(Δ_π f)_x − (Δ_σ f)_x|  over π,σ with Δ_π g = Δ_σ g
    max f_x(A) − f_x(B)          over legal A ⊆ B with g_x(A) = g_x(B).

Thus a per-key ambiguity allowance k_x needs only **nested** tests.
One can even use different helpers simultaneously, adding their
functions. A drop of the sum vanishes exactly when every drop does.

**Necessity.** Slide x past B minus A, using a fixed legal ordering
of A, then B minus A, then the remainder. Both placements are legal.
The g increment of x is nonincreasing through the slide, hence
constant if its endpoints agree. In each adjacent swap the increments
of the two swapped keys sum to the same value before and after, so
the other increment also stays fixed. This witnesses the stated
difference in f with identical complete g answers.

**Sufficiency.** Write v for the common helper vector, v(S) for its
sum on S. Then v(S) ≤ g(S) by moving S to the front, and equality
holds on all prefixes of either order. Equality sets are closed
under intersection and union by submodularity. If A and B are the
two contexts for x, all of A,B,A+x,B+x are tight, hence so are
A ∩ B and (A ∩ B)+x. Thus g_x(A ∩ B) = g_x(B) = v_x. Apply the
nested bound between A ∩ B and B. Since f_x(A) ≤ f_x(A ∩ B),
this proves one direction, and interchange A and B for the other.

Given the helper output, take any consistent order and use its
f counts as predictions. The total absolute error is at most Σ k_x.
If exact counts are wanted, the [symmetric copy correction](../repair/COUNT_REPAIR.md)
allows these errors even when individual winning occurrences are
unknown. With zero allowances one can just decode the original
basis by minimising public tie indices at the recovered counts.

## Optimising the helper

Use one variable g(A) per ideal, g(∅)=0. Impose nonnegative integer
increments and diminishing returns. For every nested test with
f_x(A)−f_x(B) > k_x impose

    g_x(A) ≥ g_x(B) + 1.

Minimise the sum of the first available increments, one per key.
One can always subtract the modular function of last available
increments first, so these minima may be set to zero.

This integer programme gives **exactly the minimum number of
occurrences** for a helper matroid whose greedy counts give the
required bounds. Indeed a helper with c_x occurrences has first
increment at most c_x. Conversely create c_x copies, where c_x
is the first increment of the solution, and on copy sets Y take

    min over ideals A of  g(A) + |Y minus copies of A|.

This is a matroid rank. Diminishing returns on legal steps gives
submodularity on ideals by adding one difference in a common legal
order. Use intersection and union of minimisers as in the
[ideal extension proof](../exchanges/SWAP_COMPONENTS.md#turning-a-component-into-a-matroid).
The uncovered counts are submodular jointly in Y and A, and each
term is monotone with unit steps in Y. At the copies of an ideal
I, adding I minus A to A costs at most the uncovered count, so
the minimum equals g(I). Greedy on the copies therefore returns
the desired increments. A zero-copy key needs no position query.

For exact recovery it suffices to impose the tests only at single
steps B=A+y. Thus the helper just has to change on every adjacent
swap changing f. It can also change on others, and the magnitudes
of the two changes need have no numerical relationship.

## A bound from the transfer amounts

For simplicity take all orders possible. For each square define

    w(x,y,S) = f_x(S) − f_x(S+y) = f_y(S) − f_y(S+x)

with distinct x,y outside S. Let l_x be the largest number of
positive drops of f_x on a chain adding all other keys one by one.
Every exact helper costs at least Σ l_x by the single-step tests.

**If the positive w values take only b distinct amounts, an exact
helper costs at most 5^b Σ l_x.** When b=1 the lower bound is exact.
The amounts themselves can be arbitrarily large and need not have
any common divisor. In particular if all positive transfers are
at least D, this gives at most 5^b n/D copies on an n-occurrence
problem. The relevant number of amounts can be counted separately
in each connected component of the graph of positive squares.

Here is a construction. Replace each distinct positive amount by
one unknown z_i ≥ 1, retaining all zeros. Require that on every cube

    w'(x,y,S) + w'(x,z,S+y) = w'(x,z,S) + w'(x,y,S+z).

The original amounts are feasible, since both paths telescope.
There is an integral solution with every entry at most 5^b. Indeed
minimise the sum of entries and take a vertex of the compact optimal
face. Choose b independent tight rows. Cube rows have Euclidean norm
at most four and lower-bound rows are unit rows. Cramer's rule,
multiplying through by the absolute determinant, gives integral
entries at least one. The numerator determinants are bounded by 5^b
by Hadamard's inequality, even with the right-hand column substituted.
For b=1 just set the entry to one.

Integrate backwards for each x. Define g_x(S) to be the total new
drop on a path from S to all keys except x. The cube constraints
make this independent of path, since adjacent transpositions suffice.
The drops are nonnegative, so these marginals decrease. Their symmetry
in x,y makes the sum of the marginals along any path from ∅ to A
independent of path as well. This defines the required g. Its first
increments are at most 5^b l_x. In a cube, any nonzero terms involve
x, so the construction can indeed be separated by graph component.

### Why the chain lower bounds need not add up to the optimum

On four keys a,b,c,d sum four ordinary ranks. Use rank one on each
of cd, bd and abd, and uniform rank two on acd, with loops outside
the indicated sets. This has a ten-copy presentation. The longest
drop paths for a,b,c,d have lengths 2,2,2,3 respectively. The first
three are bounded by their singleton values and the last by its
three other keys. Witness paths add bdc, ad, da, and bca respectively.

Every exact helper actually needs ten copies. Write A(S),D(S) for
its a and d increments. The target requires strict drops giving

    A(∅) > A(b),    A(bd) ≥ 1,
    D(∅) > D(a) > D(ab),    D(b) > D(bc) ≥ 1.

The positive lower bounds come from a further drop when inserting
c and a respectively. The common square over b forces

    A(b) − A(bd) = D(b) − D(ab).

Consequently A(∅)+D(∅) ≥ 6, one more than their summed path bounds.
The other two keys still require two copies each.

## Escaping the heavy-key example

Let h be **any** ordinary rank on m leaves. The target on leaves
alone is d h. As soon as x appears the target is constant d h(all).
This includes the quadratic obstruction with t=1. Use the helper

    g(S) = h(S minus x) + Σ_{leaf i} 1[S meets {x,i}].

Its copy cost is at most 3m. A leaf-leaf swap affecting f must occur
before x and already changes h. Every swap involving x changes the
corresponding pair rank, and no other term can cancel a drop. Thus
the answer is exact. More directly, solve h once, compare x with
each leaf, and retain the h winners cheaper than x, with multiplicity
d. Give x the rest. This last version costs m comparisons outside
one m-element call. No knowledge of the input order was assumed.

For the original example, the heavy key permits m/2 consecutive
positive drops of its marginal. Hence the linear helper cost has
the right order. The replicated examples have arbitrarily small
helper cost relative to occurrence count. For any grouped problem
one may also split each key's copies into consecutive chunks of size
at most d and pad with loops to make every group exactly d. There
are at most u+n/d chunks. Their comparisons are simulated with the
original keys and public tie breaks. This removes unequal group sizes
as a formal restriction. It does not prove small helper cost.

## Target for general optimisation

Use the proxy preparation from [signed sketches](SIGNED_SKETCH.md#a-criterion-for-the-general-problem),
with at most n/32 expected wrong membership bits. Instead of a signed
fit, it suffices to find an exact helper of expected size at most n/8.
Run it as one ordinary recursive call, then repair the proxy answer
at rate 1/4. The expected combined volume is at most 13n/16 as before.
For instance a sufficient structural bound is 5^b Σ l_x ≤ n/8.
A helper can be chosen after any expected linear comparison preparation.

For an inexact helper of size n/16, even Σ k_x ≤ n/1024 suffices.
Use a single [square](../repair/SQUARE_REPAIR.md) on the symmetric proxy copies
at rate 1/16, costing at most n/8 + 32 Σ k_x in expected volume.
The final repair of the exact proxy costs at most 11n/16, giving
at most 29n/32 in total. It remains open how to obtain these
preparations in general. In particular the chain bound alone can
be large on a sum of pair ranks where all the relevant comparisons
can instead be asked directly.

[Lean](../../LinearMatroid/CountCover.lean) proves the intersection argument
and the intervening-key identity for a slide. [Double integration](../../LinearMatroid/IntegrateDrops.lean)
constructs the integer submodular function from a symmetric cube table
and proves that it has the prescribed drops. Its fields ignore
already inserted keys and ignore x in the table for x. The construction
of orders, integer programme, determinant estimate and cost bounds
are written proofs. The [test](../../scripts/check_count_cover.py) compares both maxima on
small instances by enumerating all compatible orders.
