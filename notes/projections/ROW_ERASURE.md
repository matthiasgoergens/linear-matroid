# Replacing hidden quotients by ordinary row contractions

Fix a matroid M, a basis B of reference rows and a width d ≥ 1.
Specify any family of sets P including the empty set. In the
[nomination application](ROUND_DEFECT.md) these are the true
weight prefixes. Say a matroid passes if, after contracting each P
separately, the matroid on B has no circuit larger than d. Keep
contracted labels as loops throughout.

Let h be the minimum rank loss of a quotient of M that passes.
Let k be the fewest reference rows whose contraction makes M pass.
Then

    h ≤ k ≤ d h.                                                  (1)

For a chain of sets revealed in increasing order there is an online
scan using no quotient oracle that contracts at most (2d−1)h rows.
The factors d in (1) and 2d−1 for this scan are both sharp, even for
binary matroids with a single nonrow.

This is a description of the hidden parameter. The scan uses only
unweighted operations **given the sets**. Producing the full chain
by sorting would cost too much. Two-copy nomination needs neither
the chain nor the contractions. We can use the scan to bound its
cost in analysis, or on any available subchain to lower-bound the
defect of the full chain.

## The initial row circuits suffice if the quotient is known

Take a passing quotient Q losing h ranks. The defect

    Δ(S) = r_M(S) − r_Q(S)

is nondecreasing, since every rank gain in Q is also a gain in M.
B spans Q. Choose a basis I of Q inside B. There are h omitted rows.
Take Z to be the union of their fundamental circuits in Q on I.
This uses the empty-set test and gives |Z| ≤ d h, including loops.

Each omitted row is spanned in Q by Z ∩ I, so r_Q(Z) = |Z| − h.
In M the rows are independent. Hence Δ(Z) = h, already the maximum
possible defect. For every S the difference between the ranks on
Z ∪ S and on Z is therefore identical in M and Q. In other words

    M/Z = Q/Z.

Contracting more reference rows preserves all tests. At each P it
amounts to contracting rows in the tested row matroid, and every
circuit after contraction is contained in a circuit before contraction.
Thus M/Z passes. The other inequality follows because row contractions
are themselves quotients.

In particular at d = 2 the existence of any passing quotient of loss
h implies that **the same 2h exceptional coordinates suffice for all
arrivals** in the two-endpoint formulation. They can be chosen using
only Q on the original rows.

## A scan when the quotient is unknown

Start with Z empty. For each P in chain order, while the row matroid
of M/(P ∪ Z) has a circuit C of size s > d, add any s−1 rows of C to Z.
Each action uses fresh rows and earlier tests stay satisfied. At the
current test all of C is now in the closure of P ∪ Z.

For the proof take any fixed passing quotient Q. At an action let
X = P ∪ Z before adding the rows and Y = X ∪ C. Write m and n for
the respective M and Q rank gains on going from X to Y. Then

    m = s−1,       s ≤ d(s−n).

Indeed in Q/X every member of C remains redundant given the others.
On C there are no coloops and every circuit has size at most d,
by the test at P followed by contraction of Z. The s−n fundamental
circuits relative to any basis cover C.

Thus t = m−n = Δ(Y)−Δ(X) is at least one. We pay

    s−1 ≤ d t + d−1 ≤ (2d−1)t.

The newly added s−1 rows span C over X in both matroids. So the
defect after adding them is exactly Δ(Y), and it can only increase
before the next action. This telescopes against h. In particular a
scan spending a rows certifies

    ceil(a/(2d−1)) ≤ h ≤ k ≤ a

for the supplied chain. On a subchain only the lower bound on the
full h follows. For example a constant number of true quantile cuts
can be supplied in linear comparisons, with no ordering inside bins.

### At most one action per actual arrival

Suppose the preceding prefix is P and a single new label x creates
a long row circuit C. Over P ∪ Z the rows in C were independent,
since a dependent proper subset would stay dependent and a circuit
of that size was excluded. Thus x raises rank and is spanned by C
over P ∪ Z. After the action, contracting the new rows and x has
the same effect as contracting C over P ∪ Z. This is an ordinary
row contraction of the preceding passing test. No second action
is needed. Also x must be a true greedy winner, since it raised rank
even with Z present. Losing labels can be skipped in the analysis.

At width two there is an especially simple way to run the scan.
Keep the independent parallel classes of surviving rows. Express x
using a minimal set of classes, by taking its fundamental support
in a basis of representatives. If there are s ≥ 3 classes, force
one representative from each of any s−1 of them. The last class
is grounded by x. Otherwise process the usual merge, grounding or
no-op. The class description follows by induction as in
[the two-endpoint test](PREFIX_ROWS.md).

## Sharp example

Use 2d coordinate rows in two equal blocks over GF(2). The only
outsider x is the sum of all rows. Put x first. After x the rows
form a single circuit of size 2d. To bring this down to d by row
contractions takes exactly d rows. Later prefixes only contract
more rows. The chronological scan uses 2d−1 rows.

Project instead modulo the sum of the first block. The initial
row matroid has just that block as a circuit. Contracting x creates
a second disjoint circuit on the other block. Both have size d.
Thus h = 1. This shows sharpness of the scan's accounting for the
specified rule, without a lower bound for other online algorithms.

## Checks

[Lean](../../LinearMatroid/RowErasure.lean) proves equality of all
contracted gains at saturation, transfer of the width test given
the contracted quotient test, the support-union bound, the local
bill and its telescoping over a sequence satisfying the group
rank inequalities. The matroid facts giving those premises and
the one-action argument above are written proofs.

[The binary checker](../../scripts/check_row_erasure.py) enumerates all complete
flags through rank four and all linear quotient kernels at each
rank. A flag is the sequence of spans of the growing prefix, with
repetitions removed. At rank four this covers 315 flags and 67
kernels. The checker also verifies the sharp examples for d = 1
through 4. It does not enumerate nonrepresentable quotients.
