# Processing the second basis backwards

[Independent representatives](HALL_PREREQ.md) let the reverse procedure keep common winners and obtain a basis using public predecessors of actual exchange candidates.

The [two-target proof](HALL_PAIR.md) uses two scans whose starting
sets grow. Can we obtain a whole sequence automatically by running
a basis exchange algorithm backwards?

There is a reverse procedure with distinct partners, compulsory
comparisons and simultaneous rank witnesses. **It can fail the
public exchange condition even on five binary columns, for every
choice of pivots.** The obstruction involves fixing common winners
while imposing a particular order on the other exchanges.

## Reverse procedure

Use the usual first answer order A with fixed basis G, public order
P and second order p with basis H. Initially K is empty. Visit H
in reverse p order. At x put

    J = K ∪ {labels strictly before x in p}.

If x belongs to G, select y = x. Otherwise start with J and adjoin
the strict A-predecessors of x in an A-extension putting x as early
as possible. Select the first label y that kills x. Keep only y
from this temporary scan, inserting it into K.

The following invariant holds. Each unprocessed H winner raises rank
over its strict p-prefix together with K. It holds initially. In
particular x is live over J. When x is outside G the temporary scan
must kill it, since x loses over its strict A-predecessors. The
trigger y raises rank even over the enlarged set, hence wins in the
chosen A-extension. It belongs to G, lies outside K and follows x
in p. For any earlier unprocessed winner z, the new y raises rank
even over the context of z with z adjoined, since that is contained
in J. Consequently adding y preserves the gain of z.

Thus the procedure selects all of G without repetition and fixes
every common winner. Each pair y ≠ x has y before x in A and x
before y in p. If K is a P-ideal at that step, we also have a
possible exchange. The temporary scan starts with a union of
P-ideals and exposes a rank square with x and y both available.

In ordinary basis language, the unprocessed H winners together with
K always form a basis, by the invariant and the cardinality. The
rank guarantee concerns this one changing basis. It gives no claim
about the complementary set in [Gabow's conjecture](../../OPEN_PROBLEMS.md#gabow).

## Example with no successful pivot choices

Use independent binary vectors b,c,d and set e = c+d, f = b+c.
The only public comparisons are e before b and d before c.

    First order     d c e b f      G = {b,c,d}
    Second order    f e b d c      H = {b,e,f}

The common winner b is fixed first. Now K = {b} violates e before
b. At e the context contains b and f, hence already spans c.
Only d can be chosen. This forces the last choice c at f. Even if
we allow *any* fresh first winner raising rank over the context,
the choices are unique.

Neither nontrivial pair is a possible exchange. With d and e both
available, neither c nor b can already be present, and f alone
cannot make d and e parallel. With c and f available, d must
already be present. If e is present c is spanned, and if e is
absent b also has to be absent, so the pair cannot be parallel.

There are two useful ways around this specific failure.

* Allow a common winner as a partner. Starting at the empty set,
  d dies at b after f,e. Starting at {d}, c dies at e after f.
  These are the nested scans of the two-target proof.
* Keep the common winner fixed but drop the reverse rank constraints.
  The pairs d with f and c with e are legal, witnessed after {e,b}
  and {d} respectively. Their first-cell comparisons are compulsory.

The example therefore separates the reverse procedure from the
matching problem. It does not rule out longer sequences of nested
scans with more flexible starting sets.

## Checks

[HallReverse.lean](../../LinearMatroid/HallReverse.lean) constructs
a complete reverse run, including the invariant and the exchange
claim conditional on the retained set being an ideal.
[The finite check](../../scripts/check_hall_reverse.py) enumerates
the answer cell, all possible exchange witnesses and all relaxed
pivot runs for the example. The example is checked in Python and
proved above in words.
