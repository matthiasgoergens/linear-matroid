# Block selection and which moves pay

This note is about worst inputs and about moves that do not depend on
a prior. It does not prove a linear bound. It gives one certificate
that contains both the Borůvka step and selection, a reduction of the
conjecture to a constant-fraction step, and an account of which moves
can pay for themselves. The model is the usual one: the matroid is
known, structure is free, only comparisons cost.

**What was already in the repository.** Section 1 is not new. The
quotient inclusion and the pair M/B, M|A are in
[QUOTIENTS.md](QUOTIENTS.md) and [MINORS.md](MINORS.md), which I had
not read when I wrote [GHOSTS.md](GHOSTS.md). The whole-set case of
Lemma 2 (girth and cogirth tails) and the packing of disjoint
circuits or cocircuits are in [THEORY.md](THEORY.md), "Further linear
cases". Proposition 3 is a weaker form of the one-sided lemma of
[UPPER.md](UPPER.md) section 2, which is proved there with the
fixed-size sampling count. The pivot at the rank with its deficit is
UPPER.md section 1. The target of section 5, a progress theorem that
combines quantile selection with local certificates, is stated at
the end of [COVERS.md](COVERS.md), and [LOCAL.md](LOCAL.md) bounds
what local solvers alone can do. What I believe is added here is
small: the trace form of Lemma 2 for arbitrary overlapping blocks,
the walk form of the pivot account and the dense set account.

Labels: **exact** (proved here or in Lean), **derived** (short proof
from cited facts, not formalised), **sketch**, **gap**.

## 1. Quotients

Let Q and M be matroids on the same ground set. Q is a quotient of M
when r_Q(A + x) − r_Q(A) ≤ r_M(A + x) − r_M(A) for all A and x.

**Lemma 1.** (Exact, [Lean](LinearMatroid/Quotients.lean) `sandwich`,
`count`.) If Q is a quotient of M then on every strict order
G(Q) ⊆ G(M).

The proof is one line: a winner of Q raises r_Q over its predecessors,
so it raises r_M. The condition is also necessary if the inclusion is
to hold on every order.

So a chain of quotients Q ≼ M ≼ P gives G(Q) ⊆ G(M) ⊆ G(P). Winners of
Q can be contracted and losers of P deleted. The ghost lemma of
[GHOSTS.md](GHOSTS.md) is the case Q = M/Γ plus loops and
P = M∖Γ plus coloops. Truncation is a quotient, so the basis of a
truncation is found by solving the matroid first and selecting after.
Karger sampling uses the lift M|R plus coloops.

## 2. Block selection

For a set S let

    τ(S)  = min{ |C ∩ S| : C a circuit,   C ∩ S ≠ ∅ } − 1,
    τ*(S) = min{ |D ∩ S| : D a cocircuit, D ∩ S ≠ ∅ } − 1,

with the value |S| when no circuit, respectively cocircuit, meets S.

**Lemma 2.** (Exact by the proof below. Checked by brute force in
[check_blocks.py](check_blocks.py).) On every order the τ(S) lightest
elements of S are winners and the τ*(S) heaviest elements of S are
losers.

*Proof.* A loser e in S is the heaviest element of a circuit C. Then
C ∩ S contains e and at least τ(S) other elements, all lighter. The
second claim is dual. ∎

Finding the τ lightest and τ* heaviest of S costs O(|S|) comparisons,
deterministically. Blocks may overlap.

* S a vertex star in a graph without loops: τ = 1. This is the
  Borůvka step.
* S the whole ground set: τ = girth − 1 and τ* = cogirth − 1. For a
  uniform matroid this decides everything by one selection. For any
  matroid with linear girth or cogirth, for example a random binary
  matroid of rank n/2, one selection decides a constant fraction.
* Direct sums of uniform matroids: one block per component.
* S a circuit: τ*(S) ≥ 1. S a cocircuit: τ(S) ≥ 1. These are the
  disjoint packings of THEORY.md.

**Block number.** For a budget β let π_β(M) be the largest number of
distinct certified winners, or of distinct certified losers, over
families of blocks of total size at most βn. A matroid with
π_β ≥ α·min(r, n − r) on the matching side admits a deterministic
step of the kind required in section 3.

## 3. A constant-fraction step suffices

**Step P(α, β).** For every matroid without loops and coloops and
every order, at most βn expected comparisons certify either αr
winners or α(n − r) losers.

**Proposition 3.** (Sketch at the level of the KKT analysis. It uses
the O(n) verification of [THEORY.md](THEORY.md).) If P(α, β) holds
for all matroids then the minimum basis costs O(n) expected
comparisons on every input.

*Sketch.* Let s = min(r, n − r) and aim at T ≤ c(n + Ks). By duality
take r ≤ n − r. Apply P for O(1/α) rounds. Each round removes a
fraction α of the rank or at least αn/2 elements. Stop when the
ground set is below 3n/4, which pays directly, or when the rank is
below r/8. In the second case sample half of the elements, solve the
sample, discard the heavy elements by verification and solve the
rest, which has rank at most r/8 and expected size at most r/4. The
measures of the two instances sum to at most c(n/2 + r/4 + Kr/4),
which is below c(n + Kr) by at least 3cn/8. ∎

P is weaker than the conjecture only away from balance. At n = 2r it
is the conjecture, since a linear exact algorithm run for twice its
expected cost decides everything with probability 1/2.

## 4. Which moves pay

Assume T ≤ c(n + Ks) for all smaller instances. A move pays if its
cost plus the bounds for what remains stay within c(n + Ks).

**Pivot.** (Exact arithmetic, Lean `pivot`, `pivot_gain`.) Split at
the k lightest elements A, at cost c′n for selection. Let ρ, ν be
rank and nullity of A and ρ′, ν′ those of M/A. Let
W(k) = ρ − ν be the walk that goes up at winners and down at losers.
Then

    s − s(M|A) − s(M/A) = distance of W(k) from the interval
                          between 0 and W(n).

The pivot pays exactly when the walk leaves the interval spanned by
its endpoints by more than (c′/cK)·n. Quickselect in a uniform
matroid is the extreme case. A worst order keeps the walk inside the
interval at every scale that matters: winners and losers interleave
evenly. Random weights on a graph do this.

**Dense set.** (Derived, Lean `dense` for the count, checked in
check_blocks.py.) Let n = 2r and let X be any set, not a prefix, with
nullity exceeding rank by more than about n/(2K). Solve M/X. Its
winners are final. The remaining instance has n − r + r(X) elements
and rank r(X). Both instances are unbalanced and the two bounds sum
to less than c(n + Ks). This move does not look at the order.

**Blocks.** A block S solved by selection costs O(|S|) and pays when
τ(S) or τ*(S), on the smaller side of M, is a constant fraction of
|S|. A block solved by recursion on M/(N∖S) pays only if more than
about half of S wins there. Recursion on a balanced block never pays.

## 5. What is left

(Gap.) The hard instances for these moves are balanced matroids with

* no set whose nullity exceeds its rank by Ω(n),
* block number o(n) for every constant budget,

together with an order whose walk stays within o(n) of its endpoint
interval. Bounded degree graphs are excluded by stars, uniform and
high girth matroids by one block, direct sums by components and
truncations of easy matroids by Lemma 1. I do not have an example
that survives all of these and iterated uses of Lemma 1, and I do
not have a proof that none exists. A structure theorem of the form
"every matroid has a quotient or a lift, solvable with a smaller
constant, that decides a constant fraction" would finish the
problem. Its truth is open.

## Verification scope

Lean proves Lemma 1, its counting form, transitivity and the
arithmetic of the pivot and dense set accounts, with no axioms beyond
the standard three. `check_blocks.py` held on 800 random binary
matroids with 9,600 blocks (seeds 1 and 7). Lemma 2 has the written
proof above. Proposition 3 and the profit accounts of section 4 are
written arguments. Nothing here bounds the worst case.
