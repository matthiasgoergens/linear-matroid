# Research problem — prove or refute Grace–van Zwam Hypothesis 4.2

**Status (23 December 2026).** Treat as a conjecture. A targeted literature
search found no resolution of this precise statement. The authors disprove
an earlier formulation with vertical connectivity. Their counterexample
does not settle the version below.

**Source.** Kevin Grace and Stefan H. M. van Zwam, *On Perturbations of
Highly Connected Dyadic Matroids*, [published paper](https://doi.org/10.1007/s00026-018-0396-y).
Numbering here follows [arXiv v3, §4.2, p. 21](https://arxiv.org/pdf/1712.07702v3#page=21).
See also Theorem 3.6 and Corollary 3.7 for the older conjecture.

## Statement to test

Fix a finite field F and a **proper minor-closed class C of F-represented
matroids**. Are there positive integers k and t, uniform over C, such that
every Tutte k-connected M in C is a rank-at-most-t perturbation of some
F-represented N satisfying at least one of these conditions?

1. N has a frame representation (at most two nonzeros per column).
2. The dual of N has a frame representation.
3. N is confined to a proper subfield of F.

Use the paper's represented-matroid conventions. The perturbation compares
compatible matrix representations on the same labelled columns, with a
difference matrix of rank at most t. An entry count or a bound on the
difference of the two total ranks would be a different condition.
In the [connectivity convention used here](MINORS.md), every cut (A,B)
must satisfy λ(A) ≥ min(k−1, |A|, |B|). Hypotheses 4.3–4.5 in the paper
are separate statements with different assumptions or conclusions.

## First target — the binary case

Over GF(2) the third alternative disappears and frame matrices give
graphic matroids. For a refutation one needs a **single** proper class
and a sequence in it with both connectivity and minimum perturbation
rank to the union of graphic and cographic matroids tending to infinity.
It suffices to exhibit one fixed binary matroid excluded as a minor of
every example. Conversely every proper minor-closed binary class excludes
some fixed binary matroid. Thus one may work with one excluded minor at
a time. Varying the excluded minor with the example loses the quantifier.

### A simpler sufficient counterexample criterion

Look for such a sequence with rank and corank both at least δn for some
fixed δ > 0. The perturbation obstruction is then automatic. Here is
a short argument for this reduction, independent of the conjecture.

Suppose a representation of M differs by rank ≤ t from a frame matrix
of rank s. Then s ≥ δn − t. The frame row space has a basis of s rows
with total support at most 2n, by selecting independent original rows.
For large enough n, s ≥ δn/2 and s ≥ 2(t+1). Take the t+1 shortest
basis rows. Their union of supports has size at most
2n(t+1)/s ≤ 4(t+1)/δ. The intersection of the two row spaces has
codimension at most t in the frame row space, since the rows of their
difference span all discrepancies modulo the other space. Consequently
some nonzero combination of these t+1 rows belongs to the row space of M.
Its support contains a cocircuit of M of bounded size. This contradicts
unbounded Tutte connectivity. For a cographic target, take orthogonal
complements of both row spaces. The two intersection codimensions swap,
so the same proof yields a bounded circuit. The argument works over any
fixed prime field with frame and dual-frame targets.

Thus a first intermediate question is whether every sufficiently
Tutte-connected, balanced binary matroid must contain any prescribed
binary minor. A positive answer to this intermediate question would still
leave the unbalanced case and the full structural statement unresolved.

## Why it matters for optimisation

By [the separation and perturbation reductions](MINORS.md), a proof for
GF(2) would give deterministic linear comparison complexity throughout
each proper minor-closed binary class. For other prime fields the current
argument gives expected linear comparisons. Over a nonprime field the
subfield alternative needs a separate algorithm. A counterexample to the
structural statement would block this route, without itself implying a
superlinear comparison lower bound.

The conjecture and the intermediate criterion above are written research
notes. No Lean proof in this project assumes the conjecture.
