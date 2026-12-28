# A further error needs a fresh suspect

Use the [two-suspect notation and lemmas](TWO_SUSPECTS.md). Rows are
the guessed basis H. An error is a row missing from the true basis.
A hit of x is a cheaper outsider y that could exchange with x given
the public comparisons P and satisfies x F y in the guessed order
constraints. Write N(x) for these hits, q(x) for the true position.

Suppose every row x in S is an error with sole hit a(x). Let C be
another error. Assume

1. No x in S precedes C in F.
2. If x,z belong to S and x F a(z), then q(x) ≤ q(z).

**Then C has a hit outside a(S).** There is no size limit on S or
on N(C). Condition 2 allows earlier rows to precede later suspects in
F. In particular it holds if each suspect has only its own row as
an F predecessor among S.

## A comparison algorithm

Find the singleton rows by two rounds of batched minima. Group them
by sole hit. Each group contributes at most one error. Let B be the
set of group labels (the hits). In a third round find, for every
other row C, the cheapest public candidate outside B and compare it
with C if it exists. If there is no hit outside B, we can test C
as a centre, even if C has thousands of hits.

Here is one sufficient public test. Form D(C) from the labels in B
that are public candidates for C. For every row x in the groups
indexed by D(C), require that x does not precede C in F and that
among D(C) it precedes only its own label. If every group in D(C)
has an error, apply the theorem to those errors. C must be correct.
Otherwise a group has saved one unit of the error allowance, enough
to pay for C.

Thus we may retain **one extra row per disjoint set D(C)** with
no increase to the singleton error allowance. Empty sets are fine.
One can choose the best disjoint family by uncharged computation.
All three rounds together use expected O(n) weight comparisons.
This is a local gain. It gives no constant fraction guarantee for
arbitrary inputs. Overlapping centres may try to spend the same saving. The
[shared sweep](SHARED_SWEEP.md) handles them under a stronger test.

## Why sweep the true order?

We use q only in the proof. Put Q = {v : q(v) < q(C)}, K = O_C,
where O_x excludes x and all its F successors. For n from 0 to q(C)
put

    Jₙ = intersection of O_x for x in S with q(x) ≥ n,
    Iₙ = (Jₙ ∩ (K ∪ Q)) ∪ {v : v in Q and q(v) < n}.

The first part keeps all potentially useful labels outside the
remaining rows' successor sets. The second restores a growing true
prefix. Each Iₙ is a P ideal making C available, since C belongs to
Jₙ and every P predecessor of C lies in Q. Any hit for C using Iₙ
as its prefix is an original hit, since new labels lie in K.

Suppose all hits of C belong to a(S). We prove C raises rank over
every Iₙ. At zero no hit is present since x F a(x) for each x in S.
The prefix lemma gives the claim. At the end Iₙ contains Q, which
contradicts C being an error.

For the step let U = Iₙ₊₁. Suppose U spans C. Scan U in an F order
putting L = Jₙ ∪ K first. Within each part put O_a first if there
is a row z in S with q(z) = n and a = a(z). Such an order exists
by stable partition on ideals.

**The trigger y must lie outside L.** By induction C raises rank
over Jₙ ∩ (K ∪ Q), a subset of Iₙ. By projection it still raises
rank after adjoining K. That enlarged set contains U ∩ L.

So C F y, since the trigger is an outsider outside K. It is a hit,
say y = a(z). Being outside Jₙ, it follows some x in S with
q(x) ≥ n in F. Condition 2 gives q(z) ≥ n. Write D for the scanned
part of U strictly before y. The rank square says y raises rank
over D but is spanned by D+C.

* If q(z) > n, then U lies in O_z ∪ Q_z by construction, and C
  lies in O_z by condition 1. Both D and C lie in O_y by the scan
  order and C F y. Thus D+C lies in (O_z ∪ Q_z) ∩ O_y. But y
  raises rank there by the singleton rule (3).
* If q(z) = n, the tie rule puts all of O_y before y because y
  lies outside L. The restored prefix contains Q_z and z. Since
  z F y, D contains (Q_z ∩ O_y)+z. This already spans y by the
  singleton rule (2).

Both are impossible. This completes the induction.

[Lean](../../LinearMatroid/StarSweep.lean) proves the fresh-hit theorem
as `TwoSuspects.starSweep`. The comparison algorithm is a written
corollary. Removing the ordering assumptions remains open here.
