# Only later centres can force a payment

The [shared sweep](SHARED_SWEEP.md) reserves a pool B of outsiders
for a set of predictions. A singleton row x has just one hit a(x)
in B. A centre c may have many. For the *same* chosen groups and
centres we can weaken the test, still in expected linear comparisons.

As before, F closes the public comparisons P and the fundamental
exchanges of the guessed basis H. Positions q increase from cheap to
dear. The list A(c) consists of cheaper outsiders that can exchange
with c at some legal prefix under P. Its hits are those y in A(c)
with c F y.

Choose singleton rows and centres T as before. Each singleton row x
precedes only a(x) among B in F, and precedes no centre in F.
The new condition is

    y in A(c),  d F y,  c,d in T,  q(c) ≤ q(d)   imply   y in B.   (1)

**Then at most |B| of the selected predictions are wrong.** The old
test omitted the inequality. Now even if y is cheaper than c, we
may ignore it when every centre preceding y in F is cheaper than c.
Taking d = c still requires all actual hits of c to be paid.

## Checking a sufficient condition

Find singleton groups by two batched minima rounds. Fix the groups,
B and prospective centres T using the transcript. Keep P and F
frozen for the proof.

* For each outsider y outside B, find the dearest d in T with d F y.
  One batched maxima round suffices. Ignore y if there is no such d
  or this maximum is cheaper than y.
* For each remaining y and possible partner c in T we need c to be
  outside the interval (y,d] in true order. Choose either the test
  c cheaper than y or the test d cheaper than c for that pair. The
  choice may use the public data and all comparisons so far. For
  d = c choose the first.
* For each c check all its first tests with one minimum and all its
  second tests with one maximum. Drop c if either check fails.

These are a constant number of [batched extrema](../../THEORY.md#verification-and-sampling)
rounds even for dense lists. The algorithm certifies (1) in expected
O(n) comparisons for the survivors. It can discard a row because
it guessed the wrong side of an interval. We have no linear bound
here for deciding (1) exactly. Even the simple rule of always choosing
the first test after the initial maxima filter includes all rows
passing the old test for this configuration.

## Example

Take the binary coordinate basis H = {c,d,x₁,x₂}. Add four outsiders

    u = c+d+x₁,   v = c+d+x₂,   y = d,   z = c+d.

Use no public comparisons, guess H first, and take true order

    u v d y c x₁ x₂ z.

Use singleton rows x₁,x₂ with B = {u,v} and centres c,d.
The only F arcs are from coordinates to columns containing them.
Each such pair can exchange after all other coordinates. Thus the
singleton and privacy conditions hold. The old test rejects c since
y follows d in F and can exchange with c after contracting z. The
new maxima filter ignores y since d is cheaper than y. The other
unpaid column z is dearer than both centres. We keep all four rows.
The true basis is {u,v,d,c}, so the two-error allowance is tight.
This separates the tests on one configuration, not all strategies
for choosing groups.

## Proof by nested rank squares

Let S consist of the *erroneous* singleton rows. Their hits are
distinct by [uniqueness](SELF_WITNESS.md). We can also restrict T
to erroneous centres. Neither restriction is performed by the
algorithm. Write O_x for the complement of x and its F successors.
Set

    J   = intersection of O_x over x in S,
    K_c = intersection of O_d over d in T with q(d) ≥ q(c).

These are F ideals. Each centre c belongs to J and lies outside
K_c. Crucially K_c grows as c gets dearer. Use Q_c and P_y for
the strict prefixes in the true and guessed total orders q and p,
respectively.

For y in A(c) outside K_c, a centre d as in (1) exists since y is
an outsider. Thus y belongs to B. If y is also outside J, some
x in S precedes y in F, so y = a(x) by privacy. This verifies the
[loss preservation lemma](SHARED_SWEEP.md#the-common-order)
separately for every centre. Consequently

    I_c = J ∩ (K_c ∪ Q_c) spans c.

I_c is a P ideal making c available. Use any legal order with
prefix I_c followed by c. Scan I_c in p order with K_c moved
stably to the front. The first label y making c dependent is an
outsider and possible partner, after c in the scan order by the
[trigger lemma](../exchanges/EXCHANGE_SATURATION.md#two-legal-squares).
Hence y is outside K_c and follows c in p. It belongs to J and
Q_c. By (1) we have y in B, and membership in J excludes a(S).

We chose the scan separately for each c. Why are the charges distinct?
The set scanned strictly before y is

    D(c,y) = I_c ∩ (K_c ∪ P_y).

By rank symmetry y raises rank over D(c,y) but is spanned by
D(c,y) + c. If a dearer centre e chose the same y, nesting of the
two prefixes and K_c ⊆ K_e would give

    D(c,y) + c ⊆ D(e,y).

Here c belongs to J, Q_e and P_y. Thus y would already be spanned
before its second use. This contradiction gives an injection into
B minus the singleton charges. Adding those charges proves the count.

[Lean](../../LinearMatroid/SlidingSweep.lean) proves the individual square,
noncollision, simultaneous assignment and count in
`TwoSuspects.findCorner`, `noCollision`, `slidingSweep` and
`slidingCount`. The comparison algorithm and example are written
arguments. The assigned y may still follow a different centre in F.
The unrestricted matching and general linear comparison bound remain open.
