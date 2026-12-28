# Three errors need at least three suspects

Fix a comparison transcript P and a guessed cheap-first extension p
with minimum basis H. Let q be the true extension with basis G.
As in [one suspect](SELF_WITNESS.md), F is the transitive closure
of P and the arcs x → y for feasible exchanges H−x+y, x in H and
y outside H. Every F extension gives H. A **hit** of row x in H is
an outsider y satisfying all three conditions

* y precedes x in q,
* x precedes y in F,
* x and y are [possible partners](../exchanges/SWAP_COMPONENTS.md) under P.

The last condition means there is a legal prefix making the two
labels available and parallel nonloops after contraction. Write N(x)
for the hits. The comparison y < x is the only hidden test.

**Theorem.** For any two outsiders a,b there are at most two errors
x in H − G with N(x) ⊆ {a,b}. In particular the conjectured matching
of errors to distinct hits satisfies every Hall test involving at most
three errors, and every Hall test with at most two neighbours.

The interesting case is when the hit sets are {a}, {b}, {a,b}.
The prefix argument alone has a difficulty here. Putting a last
forces the first row to use a, but it might let the second row use
a successor of a while the third uses b. We will use the actual rank
dependencies on two different prefixes to rule this out.

## Using the certificate

Three rounds of [batched minima](../../THEORY.md#verification-and-sampling)
find the rows with at most two hits and their exact hit sets in
expected O(n) comparisons. Request the cheapest remaining public
candidate for each row, stopping when it is dearer than the row
or the list is empty. A third hit disqualifies that row for this test.

For each distinct hit set T of size at most two we may buy all its
rows for an error allowance of |T|. More generally pick a family of
singletons and pairs, take the union of all rows whose hits lie
inside at least one chosen set, and count the sum of the sizes as
an error allowance. Include zero-hit rows for free. Maximise number
of retained rows minus k times the allowance by free search. This
gives a certified lower bound on the score in [noisy repair](NOISY.md)
at k = 96. As usual a positive linear expected score after a linear
preparation on every two-basis instance would suffice.

The two-error bound is tight even on a union of two disjoint bases.
In the uniform matroid of rank r ≥ 2 on 2r labels with no transcript,
put H first in p. In q put two outsiders first, then H, then the
remaining outsiders. All r rows have the same two hits. Exactly the
last two rows lose. No row passes the one-hit filter.

## Tools

Use Q_x for the strict q prefix of x, ↑x for x and its F successors,
and O_x for its complement. Write +x for adjoining an element.
A set spans x if adjoining x does not raise rank.

**Triggers.** For any F extension t, scan the labels of Q_x in
t order. For an error x, the first label y making the scanned set
span x is an outsider and a possible partner of x. Different errors
have different triggers. The [prefix lemma](SELF_WITNESS.md#a-hit-already-inside-the-triggering-prefix)
says that some hit of x has been visited by then, perhaps y itself.
In particular if x has just one hit a, putting ↑a last forces its
trigger to be a. The trigger is at or after a, hence follows x in F,
so it must be a hit.

**Pivot rule.** Let I be a P ideal at which x is available and
spanned. Suppose the only possible hit when using I as the true
prefix of x is a. This includes the case when we only know all
hits would have to belong to {a}. Then a belongs to I and, writing
D = I ∩ O_a,

    a is independent over D,
    a is spanned by D+x, and x is spanned by D+a.               (1)

Indeed choose a legal order with prefix I followed by x. Put ↑a
last in the guessed order. The trigger is a, and D is exactly the
scanned set just before it. The assertions follow from the rank square.

For an error x with sole hit a this gives two useful extremes.

    a is spanned by (Q_x ∩ O_a)+x.                              (2)
    a is independent over (O_x ∪ Q_x) ∩ O_a.                    (3)

For (2) use Q_x. For (3) enlarge the prefix to O_x ∪ Q_x. This is
still a legal prefix leaving x spanned. None of the added labels
can be a hit since they do not follow x in F.

**Projection.** For F ideals J,K, if J ∩ K ⊆ I ⊆ J and x belongs
to J, then I spans x exactly when I ∪ K does. To see this, add
K − J in p order. At each step the next element has identical rank
increment starting from J ∩ K or from J, since both are scans along
F ideals and every F extension has the same basis. Diminishing returns
forces that same increment starting from I and from I+x. Thus adding
K preserves the rank difference for x. This also works when I is
not itself an ideal.

## Reducing to the triangle

Suppose three distinct errors A,B,C have hits confined to {a,b}.
No hit set is empty, and two cannot share the same singleton.

If B and C both precede both a,b in F, put ↑B ∩ ↑C last. Within
that final block put the union of ↑u over hits u of A last of all.
These are nested upsets. The triggers of B,C belong to the final
block by the prefix lemma, hence are hits since triggers are outsiders.
The trigger of A belongs to the innermost block, so it too is a hit.
Three distinct triggers cannot fit in {a,b}.

Consequently at most one row has both hits. Relabel so that

    N(A) = {a},    N(B) = {b},    N(C) = {a,b},    q(A) < q(B).

The same block argument shows that B does not precede a in F,
since C precedes both a,b. In particular B cannot precede C or A
in F either.

## The triangle is impossible

Write J = O_B and K = O_C. We have C in J. Put ↑B ∩ ↑C last.
The trigger of B lies in that block since b does, and must be b.
If C also triggered there, its trigger would be a hit following B
in F, again b. Thus C has already lost before this block. In symbols

    V = Q_C ∩ (J ∪ K) spans C.

This P ideal makes C available since J contains C. Its only possible
hit for C is a, since b is outside J ∪ K. By (1), a is spanned by
(V ∩ O_a)+C. **A must precede C in q.** Otherwise the latter set is
contained in Q_A ∩ O_a, contradicting (3) for A.

We next remove the part of V outside J. Define

    I = J ∩ (K ∪ Q_C).

It contains J ∩ K, and I ∪ K contains V. By projection, I spans C.
It makes C available, and its only possible hit is still a. Indeed
the new elements in K cannot follow C in F, and b is outside J.
By (1) the set (I ∩ O_a)+a spans C.

Now replace a by the information that forced it at A. Put

    U = (I ∪ Q_A) ∩ O_a.

This is a legal prefix for C since A is earlier than C and C precedes
a in F. Also A belongs to U since A belongs to J and precedes C in q.
So (2) for A implies U spans a. As U contains I ∩ O_a, it spans C too.

The only possible hit at U is b. The set excludes a, and any added
labels from Q_A were already in Q_C. By (1) applied at U,

    (U ∩ O_b)+C spans b.

But this set lies in (O_B ∪ Q_B) ∩ O_b. Indeed I ⊆ O_B, Q_A ⊆ Q_B,
and C belongs to O_B ∩ O_b. This contradicts (3) for B.

## Verification and remaining question

[Lean](../../LinearMatroid/TwoSuspects.lean) proves the projection and pivot
rules, the triangle contradiction and the full theorem
`TwoSuspects.twoColumns`. It uses the rank axioms and
[the same setup](../../LinearMatroid/SelfWitness.lean) as the prefix lemma,
including preservation of the guessed basis under F extensions.
The comparison count and application are written arguments.

Can every set of errors be matched to distinct hits? A smallest
counterexample now requires at least four errors and at least three
outsiders in their combined neighbourhood. The proof above uses
the sole hit of A twice. A larger obstruction might have no singleton.
