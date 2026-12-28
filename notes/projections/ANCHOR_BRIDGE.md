# One price from anywhere in the witness

[Batches of colours](COLOUR_TOWER.md) give a different route to faster progress for every fixed release size.

In the [one-pilot construction](UNORDERED_ANCHORS.md) the analysis
charges a four-set to its earliest nominee. The algorithm can use
**any** of its nominees as a price threshold, even the last. This
lets many four-sets share a comparison. We can also skip prices
entirely for columns already spanned locally.

Fix the same strict cheap-first order, basis B of q rows, independent
rate-p pilot R, answer C = F(R) and nominees zᵢ. Retain the residual
three-row term. Below a witness means a minimal four-set J for a
winner x outside that term. Recall that J misses R and **all** its
nominees precede x. Write Z(J) for their set, and a,b for the
cheapest and dearest members. Neither extreme needs to be computed.

## A sufficient certificate

For each four-set J outside R, we can list one of its pairs in
advance, or discard J by the previous structural support test.
For the rest find a set P containing Z(J) such that

1. all labels of P are at most b in price,
2. every c in C cheaper than a is spanned by (B − J) ∪ P.

Then keep J only if **every** row in J raises rank over (B − J) ∪ P.
Greedily pack the survivors, accepting a set if none of its pairs
is listed and listing all six pairs when accepting it.

Every witness passes the rank tests by essentiality since b < x.
Conversely at an accepted set, let i be any row nominating a.
By condition 2, the span used for the test includes the old test
at i, namely B − J, a and all pilot winners preceding a. Thus i
raises rank there too. This is exactly the implication needed by
the [packing proof](UNORDERED_ANCHORS.md#why-greedy-packing-is-small).
The expected number of pairs added by packing is still at most
6q(p⁻³ − 1), independently of the choices of P. One may also
discard a set as soon as a row fails, using condition 1 alone.

## At most four rounds of minima

For each J choose a pivot z in Z(J) by any public rule. Start
with P = Z(J). Until some row fails, form the request

    Q = {c in C outside the span of (B − J) ∪ P}.

If Q is empty, keep J. Otherwise find its cheapest element w.
If w is at least as dear as z, keep J. Otherwise add w to P
and continue. At either stop, every c cheaper than a is spanned
because a ≤ z. Every addition preserves condition 1 and raises
rank. At most four additions are possible, and at rank q every
row fails. In fact any pivot certified between a and b works,
and it can change between rounds.

Run this simultaneously on all J. In each round merge identical
nonempty requests and use [batched minima](../../THEORY.md#verification-and-sampling).
For each distinct request take the distinct pivots used with it,
and compare its minimum with each one just once. If D counts
distinct (request, pivot) combinations summed across the four
rounds, this takes expected O(n + D) extra comparisons. We can
choose pivots after forming requests, for example by covering all
four-sets with the same request by a small set of their nominees.
The number of four-sets alone incurs no comparison cost.

We can also start a round by adding any already known labels
satisfying condition 1. For example, find the first four labels
of C and compare them to all distinct nominees. This costs O(n)
comparisons and can finish many tests before any requests.

## A static alternative with a packing obstruction

After the support test, for every J and every c outside the span
of (B − J) ∪ Z(J), make a clause offering

* any one of the six pairs of J, or
* a comparison of c with **any** member of Z(J).

Here c ranges only over C. There are at most nine choices because
some nominee repeats. Take any cover of the clauses. Prelist the
chosen pairs. In each remaining J include in P every c found cheaper
than a compared member of Z(J), besides Z(J) itself. Both conditions
follow immediately. In particular it is enough to compare each c
against the nominees of unsampled rows in its fundamental support
against the **original** B. If c has no support on J then B − J
already spans it. This replaces a radius-seven search by direct
incidences, at the price of allowing queries to singleton nominees.

A maximal packing of clauses sharing no choice gives a cover of
size at most nine times the packing size by taking all its choices.
The packing size also lower bounds every fractional cover. Thus a
large bill for this static rule needs many four-sets sharing no
pair, with no repeated (pilot label, nominee) request across their
clauses. This lower bound concerns the rule alone.

## Why the adaptive option matters

Take q = 2s² coordinate rows over the rationals. Use s² top rows
and s groups of s bottom rows. Fix 0 < p < 1 and put
k = floor(p s²/2). Add k dense columns, then s columns supported
on each bottom group. Choose the dense matrix and the individual
group matrices with all square minors nonzero, and with each
group column nonparallel to every dense column on any four of
its group's coordinates. Generic choices work since finitely many
nonzero polynomial conditions must hold. Order the dense columns
first, then group columns, then coordinate rows.

With probability tending to one, R contains at least k top rows
and every bottom group has Ω(s) unsampled rows, by binomial
concentration and a union bound. All dense columns win and remain
independent on the sampled top coordinates alone. Thus they impose
no dependencies on pure bottom columns in the pilot or on adding
one bottom row. Each group elects as many pure columns as it has
sampled rows and its unsampled rows all nominate its next column.

Every internal four-set of unsampled rows passes the residual
support test, since the common nominee can replace any one of them.
Every dense column gives a clause on that set by nonparallelism.
Within a group either all k comparisons with its nominee are chosen,
or one missing comparison forces prelisted pairs hitting every
four-set. The latter costs Ω(s²) since each pair hits only O(s²)
of Θ(s⁴) four-sets. Across groups this is Ω(q^(3/2)) choices.

Yet four dense columns span every four-set modulo the frozen rows.
The common first-four probe above disposes of **all** four-sets
on the same event, since every nominee follows those four columns.
This separates the static cover from the adaptive span test.

## Scope

The comparison bounds start after obtaining C and the nominations.
Neither a universal linear bound on the adaptive requests nor a way
to pay the pilot from the resulting progress is established.

[Lean](../../LinearMatroid/AnchorBridge.lean) checks span transfer,
the two implications for a local test, the stopping implication and
the rank budget. The comparison accounting and separation are written
proofs. [Tests](../../scripts/check_link_peel.py) exercise the probe
with the last row by public index as pivot on every pilot in the
small-field suite, checking coverage and the full-prefix implication.
