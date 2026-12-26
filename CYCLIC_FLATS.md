# Pivots fail exactly along chains of cyclic flats

Model as elsewhere on this branch: the matroid M on m labels is known, the
strict weight order is hidden, only comparisons cost. All statements here are
pen-and-paper proofs; the two scripts named at the end check them by brute
force on small matroids. [CyclicGap.lean](LinearMatroid/CyclicGap.lean)
formalises the set-theoretic and counting parts of §1 and §2
(`symmDiff_le`, `gapSum_floor`, `chain_ge_closed`, `pivot_sum_ge`,
`block_sum_le`); it defines no matroid, closure or cyclic flat, so the facts
that Z(A) is a cyclic flat and that the Z(A_p) form a chain enter there as
hypotheses. §3 to §5 are not formalised.

Throughout M is loopless and coloopless. For a set A write

    s(A) = #coloops(M|A) + #loops(M/A).

If A is the set of the p lightest labels, s(A) is the number of labels that
the threshold cut at p settles: coloops of the restriction are winners, loops
of the contraction are losers. Equivalently it is the number of labels whose
critical exchange partner lies on the other side of the cut. A *cyclic flat*
is a flat that is a union of circuits. The cyclic flats of the dual are the
complements, so everything below is symmetric under duality.

## 1. Every set is near a cyclic flat

**Lemma.** For every A, the set Z(A) = cl(A minus the coloops of M|A) is a
cyclic flat with |A Δ Z(A)| ≤ s(A). The map A ↦ Z(A) is monotone.

*Proof.* A minus its coloops is a union of circuits, and the closure of a
union of circuits is a cyclic flat. Z ∖ A lies in cl(A) ∖ A, which are loops
of M/A. A ∖ Z consists of coloops of M|A. Monotonicity: a non-coloop of M|A
stays a non-coloop in M|A' for A ⊆ A'. ∎

## 2. Worst-case pivot yield is a public number

For a chain 𝒞 of cyclic flats from ∅ to E let its gaps be the successive
size differences g₁, g₂, ….

**Theorem.** For every order, with A_p the p lightest labels,

    Σ_p s(A_p) ≥ min_𝒞 Σ_i ⌊g_i² / 4⌋.

Conversely, if an order lists the labels block by block along a chain 𝒞 (in
any order inside the blocks), then Σ_p s(A_p) ≤ Σ_i g_i².

*Proof.* The sets Z(A_p) form a chain of cyclic flats by the lemma, starting
at ∅ and ending at E because M has no loops or coloops. By the lemma
s(A_p) ≥ |A_p Δ Z(A_p)| ≥ | p − |Z(A_p)| |, the distance from p to the
nearest size occurring in the chain. Summing over the p inside one gap of
length g gives at least ⌊g²/4⌋. For the converse, when every prefix union of
the blocks is a cyclic flat, every critical partner lies inside the label's
own block, so a cut inside a block of size g settles at most g labels, and
there are g such cuts. ∎

So with γ(M) = min_𝒞 Σ (g_i / m)², a uniformly random pivot settles at least
γ(M)·m/4 labels in expectation on every order (up to rounding), and some
order holds it to γ(M)·m. The quantity γ depends on the matroid only.

Consequences.

* Girth or cogirth at least δm forces a gap of at least δm at one end, so one
  pivot settles at least δ²m/4 in expectation under every order. This covers
  uniform matroids, the padded staircase and the padded Fourier switch.
* If a pivot settles only εm in expectation, then about 1/√ε equally spaced
  prefixes of the order are each close to a cyclic flat, and those flats
  form a chain. Bluntness of pivots is therefore always witnessed by a fine
  chain of cyclic flats that the order follows. For a nested matroid the
  cyclic flats are one public chain, so every pivot-hostile order follows it.

## 3. A uniformly random order is never hostile

**Proposition.** For every matroid, under a uniformly random order, the cut
at position q·m settles at least about min(q, 1−q)·m labels in expectation.

*Proof.* Fix e and let B be the random prefix without e. The label e is
settled iff it is in the prefix and not in cl(B), or outside the prefix and
in cl(B). With π = Pr[e ∈ cl(B)] this has probability about
q(1−π) + (1−q)π ≥ min(q, 1−q). ∎

## 4. Pair layers are public

**Proposition.** Suppose M on 2r labels has a chain of flats
F_1 ⊂ … ⊂ F_r with |F_i| = 2i and rank i (every partner at distance one, as
in the staircase). Then the partition into pairs F_i ∖ F_{i−1} is the same
for every such chain, hence a function of M alone.

*Proof sketch.* A two-element parallel class is a layer of every such chain
and can be moved to the front; induct on the contraction. ∎

**Proposition.** For any order, the set of adjacent mutual exchange pairs is
the unique perfect matching of the fundamental graph of the greedy basis on
its own vertex set (the incidence matrix is triangular in the weight order).
So it is determined by the basis and the matched label set: at most 4^m
possibilities.

Hence "the algorithm must name the hidden pairing" can never yield more than
about 2m bits, and no superlinear lower bound comes from counting pairings.

## 5. What is false and what is open

* The statement "either one global pivot settles a constant fraction, or a
  chain family fixed in advance does" is false: take K copies of U(s/2, s) in
  block order with K and s large constants. A global pivot settles at most
  one block; a fixed forest of running extrema of volume cm can be defeated
  inside each block (argument by hand, confidence about 85%, not brute
  forced). The repair is to allow pivots inside public parts.
* With an unrestricted adaptive menu of 2^{cm} forests the statement is
  equivalent to the linear-comparison conjecture itself.
* What remains open is algorithmic: Theorem 2 hands us, for free, a chain of
  cyclic flats that a hostile order must follow; coarse blocks of it are
  found by K quantile pivots in O(m log K) comparisons; following it to fine
  scale by pivots costs about Σ g·log(m/g).
* When the chain is public the problem is already solved: nested matroids,
  and laminar matroids generally, have a deterministic linear-comparison
  algorithm, verified in Lean ([LAMINAR.md](LAMINAR.md), [DIRECT.md](DIRECT.md):
  at most 35n queries). An earlier version of this note wrongly called
  nested matroids open. So the open case is precisely a hostile order that
  follows a chain of cyclic flats which is *not* public: the matroid has many
  chains and the order selects one. The nested matroid on the selected chain
  (same flats and ranks) is a relaxation of M whose optimum the laminar
  solver finds in linear comparisons once the chain is known; what is missing
  is (i) finding the chain at fine scale in O(m) comparisons and (ii)
  bounding how far the relaxation's optimum is from the true one.

## Relation to notes already in this repository

Most of this note was already on `main` when I wrote it; I found out
afterwards. What is where, as far as a search of the notes mentioning cyclic
flats shows (about 400 notes were not read, so "new" below is at roughly 80%
confidence):

* The cyclic flat attached to a prefix, its monotonicity and the rank
  identity r(P) = r(F) + |P ∖ F|: MEDIAN_REPAIR.md, ANCHOR_CHAIN.md,
  TWO_RANKS.md, PAIR_TOWER.md, RUN_REPAIR.md. They use D(P) = cl(P) minus the
  coloops of M|cl(P), which contains Z(P).
* New here: the size bound |A Δ Z(A)| ≤ s(A) (it holds for D as well) and
  Theorem 2, the squared-gap quantity γ(M). The nearest relatives count chain
  steps: RECIPROCAL_WIDTH.md with PAIR_TOWER.md, LAZY_PIVOTS.md,
  ORDER_ENTROPY.md, and the same triangle sum in PIVOTS.md for a laminar root.
* §3 (random orders): already there in stronger form, LAZY_PIVOTS.md
  ("Uniform input orders on any fixed matroid", 4n expected) and
  ORDER_ENTROPY.md.
* §4 (pair layers): both propositions are in MATCHED_CUT.md,
  RECIPROCAL_WIDTH.md and FLAT_PREFIX.md. Only the 4^m remark is unstated
  there.
* The example in §5 is PIVOT_COST.md's construction, where a lower bound for
  early-committed pivot plans is proved.
* The open problem as stated at the end of §5 is the one MEDIAN_REPAIR.md
  already ends on: "one laminar relaxation tailored to the unknown order
  would cover every witness… The comparison cost of discovering enough of
  that chain is the issue."

Two corrections to §5 follow from QUOTA_SCHEDULE.md's prediction lemma. The
nested matroid on the *full* chain {Z(A_p)} with true ranks has exactly the
optimum of M, for every matroid and order, so the "distance from the
relaxation" is not a separate question. And finding that exact chain can
cost Ω(m log m) even on a direct sum of parallel pairs (it reveals the order
in which the pairs complete), so the target has to be a coarser family, as
in MEDIAN_REPAIR.md. Measured on hostile sparse binary residuals, the chain
at K equally spaced cuts carries no more than K quantile cells with
loop/coloop pruning, the error tracks the cell size m/K (about 3% of the
rank at 5 to 10 labels per cell, 15 to 19% at 80 to 160), and the number of
distinct flats on the exact chain is about m/20.

## Checks

`check_cyclic_flats.py` enumerates all orders of 19 matroids with m ≤ 8
(uniform, staircases, nested, direct sums, PG(2,2), AG(3,2), K₄, a fan,
poset staircases, random binary) and asserts the lemma, both bounds of
Theorem 2 and the settled-count identity. Example lines: S₄ has lower bound
4, minimum over orders 8, upper bound 16; U(4,8) has 16, 20, 64; PG(2,2) has
6, 11, 25. `check_pair_layers.py` asserts the two propositions of §4 on 48
matroids with m = 8 (21 of them have a complete pair chain, each with exactly
one pairing; the number of distinct maximal adjacent matchings over all
orders is at most 225 against 4^8). Both pass.
