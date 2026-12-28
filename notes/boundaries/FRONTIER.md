# When one selection solves an entire exchange component

Fix a matroid M and the partial order learned by comparisons. A label
is available after an ideal I if it is outside I and all its predecessors
are in I. Write d(x,I) for the rank increment. In the
[possible-exchange graph](../exchanges/SWAP_COMPONENTS.md), x and y are neighbours
when at some ideal they are available together and each alone raises
rank but both together raise rank by only one.

**Criterion.** A connected component C can be solved by selecting the
k cheapest members of C for some fixed k, on *every* linear extension,
if and only if

    d(x,I) = d(y,I) whenever x,y in C are both available after I.

One may check this by exhaustive unweighted search. It is local to the
component. Other components can fail the test. Its usefulness is
independent of degree, since an arbitrarily large uniform matroid may
start with a complete graph.

## Proof

Necessity follows by putting I first and then either available label.
Its position within C is the same either way.

For sufficiency take any linear extension and record the word of
greedy decisions within C. As in [the two-rank proof](TWO_RANKS.md),
connect extensions by swapping consecutive incomparable labels. With
exactly one endpoint in C the decisions are unchanged because there
is no edge across components. For two endpoints in C the first bit
is unchanged by the criterion, and the sum is unchanged by telescoping.
Moreover the word there cannot be 01 by diminishing returns from their
equal increments. Thus the word is invariant and cutting at each
01 rise (between the 0 and 1) gives invariant sets of labels.

Every edge within C can be realised by putting its witness ideal first
and the two endpoints immediately afterwards. They have bits 10 and
therefore belong to the same block. Since C is connected, it consists
of a single block. Count the ones on any extension to obtain k.

The condition is for this partial order only. It does not assert that
a particular matroid representing the component is uniform on arbitrary
orders. Nor does failure exclude other linear algorithms.

**General target.** A linear-comparison preparation that puts a constant
fraction of labels in components satisfying the criterion (in expectation
on each fixed input) suffices for the full conjecture. Solve those
components by disjoint selections, contract their winners, delete their
losers and repeat. The expected sizes decay geometrically. One can pool
this progress with [bounded degree](../exchanges/SWAP_COMPONENTS.md#bounded-degree-preparation-conjecture).

## Any number of auxiliary answers

Suppose on every ideal the rank is the minimum of modular functions

    cᵢ + |Hᵢ ∩ I|.

Here the offsets are nonnegative integers. The signature of x is the
set of indices containing it. For example, the Hᵢ can be greedy answers
of any number of matroid relaxations with pointwise minimum rank equal
to r, once their exchange inequalities have been recorded. In this case
the offsets are zero.

An edge requires **both** a term containing both labels and a term
omitting both. Indeed at the witnessing ideal, every minimising term
must count both increments. A term attaining the minimum after both
are added must previously have been exactly one above the minimum
and count neither increment. Otherwise one of the two singleton rank
increases or the combined rank would be wrong.

Consequently, if every two distinct signatures present are disjoint
or together cover the index set, every component is monochromatic.
Equal signatures imply equal increments whenever available together.
The criterion applies, and disjoint selection suffices, even with many
terms. It suffices to check the signature condition separately within
each component one wants to solve. For two terms **all** pairs of
distinct signatures pass automatically.

For three terms this argument already has a real limit. Take rank two
on four labels with a single parallel pair A and two other labels B.
With no comparison information the rank is

    min(|I|, 1 + |I ∩ B|, 2).

Each term is needed, as seen on the empty set, A and the whole set.
The graph is connected since either member of A together with B forms
a circuit. After one member of A the other has increment zero and both
members of B have increment one. This instance is easy by nested
quotas, but cannot be one ordinary selection on its component.

## A constraint even inside a mixed component

Take any class of labels with equal increments whenever available
together, for example a single signature. If two of them are
incomparable and have opposite true decisions, the winner is cheaper.

Indeed suppose x loses before y wins. Just before x, add every missing
predecessor of y to the prefix. This ideal excludes x by incomparability
and lies inside the prefix before y. Both are available. The loss of x
persists by diminishing returns, while the win of y persists on shrinking
its prefix, a contradiction.

Thus in **any antichain of one signature**, winners form a cheap prefix.
For the [posterior approach](../prediction/POSTERIOR.md) there is a direct test.
Let a and b be the probabilities that respectively x alone or y alone
wins. Compare them and write Z = 1 if x is cheaper and −1 otherwise.
For D the difference of the two winner bits, ZD = |D|. Hence

    Cov(Z,D) ≥ a + b − |a − b| = 2 min(a,b).

Conditional Cauchy–Schwarz and Var(Z) ≤ 1 give expected squared
movement of the two membership marginals at least 2 min(a,b)².
So on hard priors with vanishing gain per comparison, incomparable
labels in the same signature with nearly equal marginals must agree
in membership with probability tending to one. The remaining problem
is exploiting this agreement when distinct signatures interact.

[Frontier.lean](../../LinearMatroid/Frontier.lean) proves the incomparable
pair rule, the local square argument and the two modular witnesses.
Graph connectivity, the selection reduction and the posterior estimate
are written arguments.
