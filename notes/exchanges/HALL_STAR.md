# Many protected insertions in one Hall test

[The forest theorem](HALL_FOREST.md) handles arbitrary paths and branching by coordinating scans recursively.

Use the [one-sided matching notation](HALL_TWO.md). Fix a test S,
remaining first winners T = G−S and second winners X outside the
partner set of S. For each x in X write B(x) for the weak A-ancestors
of x in T. Let Rₓ be the strict A-ancestors of x earlier than x in p.

**Theorem.** Suppose each t in a subset U of T has a column aₜ in X
with B(aₜ) = {t}. Then these are **all** the columns of X with
B(x) contained in U. In particular, if U = T the Hall inequality
holds, regardless of the rank.

The theorem also constrains a column c whose B set extends outside U.
It cannot be spanned by R꜀ and the weak downsets of any number of
labels in U ∩ B(c), unless it is one of the aₜ. This stronger
statement will be the one we prove.

## The scan rule

Take a column c in X and a P-ideal E leaving c available and live.
Take an A-extension q and a prefix J of strict A-ancestors of c.
Include in E all members of J earlier than c in p. Scan J in q
order starting from E, treating a repeated insertion as a no-op.

Suppose every T label s in the scan satisfies at least one condition.

* It is spanned by E and its strict q-prefix.
* Its dot x for q and p is later in p than c and every element of E.

Then **c stays live**. Otherwise consider the first insertion s that
kills it. This label raises rank over the current set, hence wins
in q. An S label would give a possible exchange witnessing c as a
partner, since s precedes c in A and follows it in p. For a T label
the first condition is excluded by its rank gain. The second makes
s live even after adding c, by the dot square over the union of the
strict p-prefix of x and strict q-prefix of s. This contradicts the
rank drop. The protecting dots can differ at every step.

## Proof of the theorem

Use ↓t for the weak A-downset and Iₜ for its strict part. Every
member of U is minimal in T. Distinct representatives of the same
t are impossible since an order starting with Iₜ then t must assign
the dot of t to each such representative. Indeed we can complete
the strict ancestors of the representative next, and only t can
take its dot. This also covers aₜ = t.

As in the [two-winner proof](HALL_TWO.md#keep-only-earlier-ancestors),

    t ∈ cl(Rₐ ∪ {a} ∪ Iₜ),       a = aₜ.                      (1)

Here a stays live over Rₐ ∪ Iₜ by the dot. Adding t kills it since
otherwise the remaining ancestors of a would have to supply a
forbidden S trigger. Exchange gives (1).

Suppose an additional c is spanned by R꜀ and the weak downsets of
some subset D of U ∩ B(c). Minimise D by inclusion. It is nonempty
since c wins in p. Every member of D strictly precedes c. Otherwise
c itself belongs to U and B(c) = {c}, contradicting uniqueness.
Write J for the union of the weak downsets in D. Its T labels are
exactly D. It is an A-ideal, so we can start an A-extension with J.

Choose u in D whose representative b = aᵤ is latest in p. In fact
c precedes b in p. Otherwise start the scan from R꜀ and all the
Rₐ ∪ {a} for representatives of D. This P-ideal lies before c, so
c is live. Every T insertion is redundant by (1), since Iₜ is
present at t. The scan rule contradicts spanning.

Now leave out b and its predecessors. Use

    E = R꜀ ∪ ⋃ {Rₐ ∪ {a} : a = aₜ, t ∈ D−{u}}.

This P-ideal lies before b, and c is available since u precedes c
and does not weakly precede any of the retained representatives.

**Why c is live over E.** It is live over R꜀ and the downsets of
D−{u} by minimality. We can extend that union
to a larger A-ideal of strict ancestors of c as long as it introduces
no new T labels. The scan rule applies from R꜀ since no insertion
after the original union can trigger a drop (apply the first-trigger
argument to the additional steps).

Every retained representative aₜ and Rₐ lie in the span of the
G winners weakly preceding aₜ. Of these winners only t is in T.
Any that also weakly precede c lie outside the upset of u. Take
their downsets intersected with the downset of c. They introduce
no new T labels, because they lie below some retained representative.
The scan rule therefore still applies. The remaining winners do
not weakly precede c. They belong to the independent basis G outside
the set of winners weakly preceding c, which already spans R꜀ and c
and the scanned ideals. Adding them cannot affect the gain of c.
Together these winners span E, as required.

Finally order J starting with Iᵤ then u. All T steps except u are
redundant by (1). The dot of u is b, later than E and c. The scan
rule contradicts the assumed spanning, proving the stronger claim.

For the original statement take D = B(c) ⊆ U before minimisation.
If c is in G it is itself in U and uniqueness applies. Otherwise
R꜀ together with the downsets of B(c) spans c. Indeed completing
the remaining strict ancestors must span it and only S winners
remain, none of which can be a trigger.

## Consequence for a search

If |X| > |T|, join columns to their B sets. Choose a deficient
subfamily minimal by inclusion. Its incidence graph is connected
and has one more column than remaining winners. By the theorem
there must be **at least two columns of degree greater than one**.
Otherwise every remaining winner would have a singleton representative.
This rules out a whole family of arbitrarily large trees. It does
not rule out paths with multiple internal columns.

[HallStar.lean](../../LinearMatroid/HallStar.lean) proves the scan
rule for arbitrary numbers of protected and redundant steps, and the
single protected step variant. The representative construction and
the counting corollary are written arguments. These are proof tools
for a Hall test, not a comparison algorithm for arbitrary matroids.
