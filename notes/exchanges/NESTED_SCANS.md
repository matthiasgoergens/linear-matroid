# A nested scan obstruction and the freedom to reorder

The [two-target proof](HALL_PAIR.md) can start its second scan with
a set containing the first seed and the first target. Can we do
this for every number of targets? With a fixed second order, **no**.
Three incomparable targets already suffice. Reordering that preserves
the second answer repairs this example.

## The rule being tested

Fix P, first answer order A, and second order p with basis H.
For each target y in G−H in some chosen sequence, take a P-ideal
K leaving y available and live. Scan p over K until y loses its
rank gain. Require that the trigger x follows y in A. Start the next
scan with any legal seed containing K+y.

The rank square supplies a possible exchange and x wins in p.
Triggers are distinct since after inserting y the old trigger is
spanned at its turn in every subsequent scan. We impose no need
for every scanned label to follow y in A, and the seeds need not
be ideals of A.

## Seven binary columns

Let a,b,c,d be independent and put

    e = a+b+d,    f = a+d,    g = a+c.

The only public comparison is b before c. Take G = {a,b,c,d} and

    p = e f g b c a d,     H = {e,f,g,c}.

The first order A adds the support comparisons to P and closes
transitively. In particular b precedes g through c. The three
targets S = {a,b,d} are incomparable. The common comparisons of
A and p are exactly P.

The first seed must satisfy r(K ∪ S) = r(K)+3, since each target
has to raise rank over a set containing K and all preceding targets.
This rules out every label in the span of S, including e,f. It
also rules out c since that requires b. Thus only the empty seed
and {g} remain.

For either seed the trigger of b is f, and the triggers of a and d
are both c. None of these three comparisons is forced in A.
**No first step works.** This differs from the [reverse obstruction](HALL_REVERSE.md),
which fixed the common winners.

Exchange the first two labels to use r = f e g b c a d. The basis
is unchanged. Now all three steps work.

| Seed | Target | Trigger |
|---|---|---|
| empty | b | e |
| b,c | a | g |
| a,b,c | d | f |

The triggers also precede their targets in the original p.

## Why reordering is generally safe after strengthening P

First replace P by Q, the intersection of A and p. Both first-cell
orders and p still respect Q. This can remove possible exchanges,
so proving the matching with Q suffices. Now choose **any** Q-extension
r with basis H. Keep Q fixed.

If y precedes x in A and the pair can exchange under Q, they must
be incomparable in Q. Hence x precedes y in the original p.
Every partner found using r with public order Q therefore works
in the original instance. Even partners found using different
second orders can be combined if the chosen labels are distinct.
A new order can lose some partners, so one should retain the
original graph as well.

This freedom is for the proof. It does not require learning any
additional weight comparisons.

## A stronger single-cycle restriction

In the [single-cycle obstruction](HALL_LOOP.md) work with Q and
let B be the second answer order obtained by adding the fundamental
inequalities at H to Q and closing transitively. Fix a minimal
deficient family of columns for the original test. They remain
nonpartners for every B-extension by the preceding argument.
Their auxiliary incidence graph is unchanged.

For **each** B-maximal column x among the cycle columns, stably
move everything outside the weak B-upset of x to the front of p.
This is a B-extension putting x last among the cycle columns.
The single-cycle argument now gives a losing label z and an
off-cycle column y with

    x <_B z,     z <_Q y,     x and z exchangeable under Q.

Indeed both z and y follow x in the new order, hence lie in its
strict B-upset. The suffix retains their original relative order.
Since z precedes y also in A, this comparison belongs to Q.
In particular no cycle column can be maximal in B on the whole
deficient family.

## Checks and scope

[NestedScans.lean](../../LinearMatroid/NestedScans.lean) checks the
rank axioms, second answer, first seed obstruction and reordered
triggers on a packed rank table. [Independent Python check](../../scripts/check_nested_scans.py)
recomputes the table from the vectors and the first comparisons by
enumerating orders. [HallReorder.lean](../../LinearMatroid/HallReorder.lean)
proves the partner transfer and the stable order construction.
The application to the cycle uses the earlier written graph argument.
A [connected binary family](SCAN_BARRIER.md) rules out this repair
in general, even with independently chosen second orders.
