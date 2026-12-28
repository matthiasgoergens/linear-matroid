# Counting false span predictions without a representation

Suppose a collection of rules says when to skip a label in greedy.
Individual rules can be wrong. What matters is how many different
errors can occur **in the same scan**. We give an exact rank test,
a sufficient condition for linear comparisons, and a family where
paying by a common matroid quotient overestimates the error by an
unbounded factor.

## A test with no weights

Minimise, breaking ties by label. A rule A → x fires at x if the
set already scanned contains A. A firing is wrong when x increases
rank. Count a label only once even if several rules fire there.

The **defect** is the largest k for which we can choose k rules
Aᵢ → xᵢ in sequence such that xᵢ raises rank over

    Bᵢ = A₁ ∪ … ∪ Aᵢ ∪ {x₁,…,xᵢ₋₁}.

This is exactly the maximum number of wrong firings over all orders.
Indeed take one witness for each wrong firing in scan order and
apply diminishing returns. Conversely, before each xᵢ insert the
as yet unseen members of Aᵢ. The rank condition guarantees xᵢ is
fresh. Finish arbitrarily.

Equivalently, minimise p(E) over monotone nonnegative integer
potentials on subsets, starting at zero, which rise strictly on
each wrong firing. Sum the increments for one inequality. For the
other take p(S) to be the longest sequence fitting in S. One can
compute this by subset dynamic programming for free in our model.

For example, suppose Q is a quotient of M on the same ground set
(all M-spans persist) in which every rule is a true span. Then
p(S) = r_M(S) − r_Q(S) works by comparing unit marginals. Below
we show why restricting the search to these potentials costs power.

## From a small defect to a linear algorithm

Fix a constant d ≥ 0 and put F = 97^(d+1). On each nonempty minor
of size n, allow expected O(n) comparisons, with a choice of primal
or dual and reversed weights in the dual. Suppose we can then find
at least n/4 distinct targets i, each with

* a set Lᵢ of at most d+1 labels containing i,
* a set Dᵢ of labels already known cheaper than i.

Use all rules

    Dᵢ ∪ (Lᵢ − {x}) → x     for x in Lᵢ.

Require joint defect ≤ n/(8F). Existence suffices by exhaustive
search using just ranks and the transcript. Then exact optimum
bases take expected O(n) comparisons on every input. No general
construction of such lists is known.

**Proof.** Sort the short lists separately. Start with H empty.
In each of d+1 rounds, for every i outside H nominate the most
expensive member of Lᵢ outside H. Collect distinct nominees W and
then add them to H. Every target gets covered since each active
list loses at least one label per round. The long sets Dᵢ cost
nothing since the nominee is at least as expensive as i.

Fix a round and use H from its start. Move H to the front of the
true order. Every nominee now fires. At most the defect of them
win in this modified scan. All winners outside H in that scan were
already original winners by diminishing returns. Exactly r(H)
of the original winners are missing from this outside set. Hence

    |W ∩ G| ≤ r(H) + defect,

where G is the original greedy basis. We deliberately used orders
unrestricted by the transcript in defining defect. Moving H to
the front can break known comparisons.

Choose the round maximising z = |W| − 96|H|. As in
[wire gaps](WIRE_GAP.md#3-extracting-a-noisy-partial-answer),
the successive sizes satisfy h₀ = 0 and hⱼ₊₁ ≤ 97hⱼ + z.
Thus Fz ≥ 24n and our **loser** predictions have score

    |W| − 96|W ∩ G| ≥ z − 96 defect ≥ 12n/F.

These are winner predictions in the opposite polarity. Apply
[accumulation and repair](WIRE_GAP.md#4-from-scores-to-an-exact-answer)
unchanged. Only the comparisons are charged.

## Why this includes the circuit argument

Here is a field-free version of the circuit hypothesis. Take at
least n/2 targets. In a matroid extension, give a bounded-depth DAG
of O(n) wires. Each gate is an extra element spanned by its inputs.
Leaves are original labels. Each target i is spanned by its output
gate together with Dᵢ. No target occurs among its own reachable
leaves. The extension need only exist.

Apply the [fan-in gap](WIRE_GAP.md#1-a-gap-that-can-be-as-wide-as-needed)
to the output list. At least n/4 targets see at most d surviving
leaves apiece after cutting off large gates, with at most n/(8F)
distinct cut gates in total. Contract those gates and restrict to
the original ground set. This is a quotient Q losing at most one
rank per cut gate. In Q each good i is spanned by Dᵢ and its surviving
leaves, by induction from the cuts. Keep an inclusion-minimal subset
T of those leaves sufficient together with Dᵢ. Set Lᵢ = T ∪ {i}.
Every rule is true in Q. For x in T, i raises rank over Dᵢ ∪ (T−x)
but ceases to do so after adding x. The unit rank bound forces x
to be spanned after adding i instead. The quotient potential applies.

For [I | A] and a partial circuit computing D as in WIRE_GAP, work
in the dual with reversed order. The outsider labels are now unit
vectors. Each original basis label is the negative of its row of A.
Adjoin all circuit forms as vectors. Its output row of D differs
from the row of A only on labels known cheaper in this dual order.
This gives exactly the required span. Transpose first if necessary
to have enough targets. Even for a nonrepresentable extension we
only need to search for the final lists, never the extension.

## A strict gap for the same rules

Take a simple graph. Give each vertex v two parallel copies in an
otherwise free matroid. Use one target per vertex, its first copy.
Its list consists of that copy and **both** copies of every neighbour.
There is no Dᵢ. A neighbour nominated from this list cannot cause
an error because its twin occurs in the antecedent. Two adjacent
centres cannot both cause errors since each would need the other
first. Conversely put all copies outside an independent set first,
then its centres. Thus the defect is exactly the independence number.

In any quotient enforcing the rules, the copies remain parallel or
become loops. Keep one per vertex without losing rank and call the
result Q. Each vertex is spanned by its neighbours. In the dual
N = Q* each vertex raises rank over all its non-neighbours (excluding
itself), by the dual rank formula. The rank of N is the loss paid.

Use words of length k on a five-cycle, adjacent when the first
differing symbols are adjacent on that cycle. The independence
number is 2^k since at most two first-symbol blocks can be used
and the bound iterates with equality. We claim r(N) ≥ (5/2)^k.

In fact each prefix block of remaining depth j contributes at least
(5/2)^j over any external set nonadjacent to the whole block.
Depth zero is the dual condition above. For the step, measure all
ranks over that external set. Write L = (5/2)^(j−1), t for total
block rank and 0,…,4 for its children in cyclic order. Then

    r(01) ≤ t − L,       r(12) ≤ t − L,

by adding child 3 to 01 and child 4 to 12. Also r(012) ≥ 2L by
taking 0 then 2, and r(1) ≥ L. Submodularity gives

    2(t − L) ≥ r(01) + r(12) ≥ r(012) + r(1) ≥ 3L.

This proves the claim. The ratio is at least (5/4)^k. For k = 1
loss three is achievable by identifying the ends of two disjoint
edges and looping the leftover vertex.

This separates certificates for prescribed rules. The lists grow
with k and these parallel pairs have a trivial exact solver. It
does not imply a comparison lower bound or a separation between
algorithms free to choose their own lists.

## Checks

[SpanGap.lean](../../LinearMatroid/SpanGap.lean) proves the potential
construction from packings, converse bound, quotient budget and
the suspended nomination error inequality. Its packing allows
extra labels between firings, equivalent by diminishing returns.
[CycleBudget.lean](../../LinearMatroid/CycleBudget.lean) checks the
recursive numerical rank inequality given its five child bounds.
[WireGap.lean](../../LinearMatroid/WireGap.lean) supplies the score lemma.
The graph and extension constructions and algorithmic composition
above are written proofs. Run [scripts/check_span_gap.py](../../scripts/check_span_gap.py)
for subset DP checks on the first two doubled instances and
independence numbers through 25 vertices.
