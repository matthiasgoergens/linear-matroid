# Two targets always have distinct partners

[Seven columns](NESTED_SCANS.md) obstruct iterating nested scans with a fixed second order.

[Reverse basis scans](HALL_REVERSE.md) give a rank invariant for longer runs, with a five-label obstruction to their public legality.

**Theorem.** Let P be any public strict order, A a stronger strict
order all of whose extensions give the same greedy basis G, and p
any P-extension with basis H. Minimise with strict priorities. For
any two distinct a,b in G−H we can choose distinct partners in H.
A partner x of y must satisfy all three conditions

* y precedes x in A,
* x precedes y in p,
* x and y can exchange under P.

There is no rank restriction. This proves the [one-sided matching
conjecture](ANSWER_ROWS.md) through rank **five**. Indeed a Hall
test of size at least three then leaves at most two winners in G
outside the test, covered by the [two-winner theorem](HALL_TWO.md).
Singleton tests follow from one scan below.

The proof works with the whole answer cell. It does not extend to
an order forcing just the two wins, as the [eight-column
counterexample](PARTIAL_HALL.md) shows.

## Scanning a prefix

Write U(y) for the complement of the weak A-upset of y. This is the
largest A-ideal that leaves y available. In some A-extension it is
the strict prefix of y. Hence y raises rank over U(y). Say y is
live over a set if it raises rank there.

Start with a P-ideal K leaving y available and live. Scan p up to
some point strictly before y, adding the labels to K. Suppose y
dies during the scan and every scanned label outside K follows y
in A. Then the trigger x is a partner. Immediately before the
insertion the running P-ideal leaves both available. Each raises
rank separately and together they give only one increment. This
is the possible exchange. In particular x wins in p since its
strict p-prefix is contained in the running set.

Taking K = U(y) and scanning the whole strict p-prefix of y gives
one partner. For two partners the key is to **keep the first seed
and add the first target**. If the next scan starts with at least
K+y, its trigger cannot be x. At the step for x it already spans x
using K, the earlier p labels and y.

If b precedes a in A, simply scan for b from U(b) and then for a
from U(a), which contains U(b)+b. The other comparable case is
symmetric.

## Choosing the first seed for incomparable targets

Put J = U(a) ∩ U(b). Start at J, scan p and record for each target
the first insertion at which it dies. Both die strictly before their
own positions since they lose in p. Rename them so b dies first and
let F be the inclusive p-prefix through its trigger. If they die at
the same insertion, choose b so that this trigger lies outside U(b).
This is possible because the trigger is outside J.

Now **discard part of the prefix**. Put

    K = J ∪ (F ∩ U(b)).

Both targets are live over K. For b this follows from K ⊆ U(b).
For a it follows from the death order, since in a tie we discarded
the trigger. Both are available since J contains both sets of
strict A-predecessors.

Scan F over K. This kills b, and every insertion outside K follows
b in A. Thus we obtain a partner for b. For a we want to start
at K ∪ U(a). This contains K+b, which will ensure distinctness.
It remains to prove that a is still live there.

## Why adding U(a) preserves the gain

Here is the general fact. Let L,U be A-ideals, a in L and

    L ∩ U ⊆ K ⊆ L.

If a is live over K, it stays live over K ∪ U. Take an A-extension
starting with U. If scanning U over K killed a, the trigger v would
be outside K and hence outside L. It would win in this extension.
Stably moving L to the front produces another A-extension. Now the
strict prefix of v includes K, a and all the earlier scan labels,
which together span v. It loses, contradicting constancy of G.

Apply this with L = U(b) and U = U(a). The second scan therefore
works and its partner differs from the first. This proves the theorem.

## What remains for larger tests

In any minimal failing Hall test there must now be at least three
targets and three remaining winners. The first seed construction
illustrates the issue in iterating the argument. For two targets,
discarding the labels above b keeps the other target live and the
two-ideal lemma lets us add everything outside its upset. With more
targets the trigger of the earliest simultaneous deaths may lie
outside the upset of only one of them. Also, later seed extensions
must preserve the independence conditions for all remaining scans.
The two-target proof makes no assertion that a pair chosen in
isolation extends to a matching for a larger test.

[HallPair.lean](../../LinearMatroid/HallPair.lean) proves
`LinearMatroid.HallPair.twoTargets` from the rank axioms, order
hypotheses, constancy of the first answer and the two missed wins.
It includes the stable move, tie handling, both scans and partner
distinctness. The rank-five corollary also uses the written
structural reduction in the two-winner theorem.
