# Predictor exploration: gaps, the pruned split, and why no counting obstruction exists

Task: find a procedure that, on every matroid and every fixed order, uses
expected O(n) comparisons and outputs a membership mask with expected
O(n/P) errors against the optimum G (then `REPAIR_FRONTIER.md` finishes in
O(n + kP)), or find an obstruction to such a predictor.

Outcome in one paragraph. Neither was achieved in full. What came out is
(1) an exact characterisation of which labels a set of quantile cells
leaves undecided, in terms of one number per label (its *gap*), proved and
checked by machine on every instance tried; (2) a proved expected-linear
bound for **every matroid under a uniformly random order**; (3) a sketched
instance-sensitive bound O(Σ_e (1 + log(n/gap_e))) for a randomised pruned
split on every order; (4) measured failure of every cell-based predictor
on orders aligned with a sparse public structure; (5) a short argument that
obstruction (b) cannot come from counting, and that in its strong form it
is equivalent to the open superlinear lower bound.

Every claim below is tagged **proved**, **sketched**, **measured** or
**conjectured**. Model throughout: matroid public, structure free, only
pairwise comparisons cost, distinct weights.

Scripts: `explore_predict_alive.py`, `explore_predict_gap.py` (run with
`nice uv run python <script> <n>`).

## 1. Partner and gap

Fix the order; write pos(e) for the position of e (lightest first) and
C_{<k} for the labels at positions below k. For a label e that is neither
a loop nor a coloop of M define its partner position K(e):

* e ∉ G: K(e) is the position of the heaviest other label of the
  fundamental circuit C(G, e). Then K(e) < pos(e).
* e ∈ G: K(e) is the position of the lightest other label of the
  fundamental cocircuit D(G, e). Then K(e) > pos(e).

The gap is Δ(e) = |pos(e) − K(e)|. It is the classical sensitivity
quantity: how many places e can move in the order before G changes.

**Lemma 1 (proved).** Let the order be cut into consecutive intervals
(cells) I_1 < I_2 < …, and let N_i = (M / (I_1 ∪ … ∪ I_{i−1})) | I_i be the
cell minors. A label e ∈ I_i is neither a loop nor a coloop of N_i exactly
when K(e) ∈ I_i.

Proof. Let a, b be the first and last positions of I_i. e is a loop of N_i
iff e ∈ cl(C_{<a}); e is a coloop of N_i iff e ∉ cl(C_{≤b} − e). If e ∉ G
then e ∈ cl(C_{<pos(e)}) and the least k with e ∈ cl(C_{≤k} − e) is K(e)
(G ∩ C_{≤k} is a basis of C_{≤k}, and e is spanned by it exactly once the
whole of C(G, e) − e has arrived); so e is never a coloop, and is a loop
iff K(e) < a. If e ∈ G then e ∉ cl(C_{<pos(e)}), so e is never a loop, and
the least k with e ∈ cl(C_{≤k} − e) is the first f ∉ G whose fundamental
circuit contains e, that is the lightest label of D(G, e) − e; so e is a
coloop iff K(e) > b. ∎

**Measured.** `explore_predict_gap.py` compares the count from Lemma 1
with a direct computation of loops and coloops of the cell minors (binary
matroids, Gaussian elimination over GF(2)) at 2, 8, 32 and 128 cells, on
12 instance families at n = 512, 2048, 8192: equal in all 36 runs.

Labels that are loops or coloops of their cell minor are decided by the
cell information alone (out, respectively in). Call the others *alive*.

**Corollary 2 (proved).** Placing every label in one of 2^J quantile cells
(O(nJ) comparisons by repeated median selection) and guessing any basis in
each cell minor gives a mask with at most
A_J = #{e : pos(e) and K(e) in the same cell} errors.

## 2. Uniformly random order: expected linear on every matroid

**Theorem A (proved, up to rounding of odd sizes).** Let M be any matroid
on m labels with a uniformly random order. After a median split, the
expected number of alive labels is at most (m+1)/2. Consequently the
*pruned median split* below finds G exactly with expected O(m) comparisons.

Pruned median split: delete loops (out) and coloops (in) of the current
minor; treat each connected component separately; in a component find the
median, restrict to the light half L, contract L for the heavy half H;
recurse on both.

Proof. Fix e and the relative order of the other m − 1 labels. K(e), read
as "the least k such that the first k other labels span e", depends only on
that order. The slot of e among the m slots is uniform and independent of
it. By Lemma 1 with two cells, e is alive only if its slot falls in the
half determined by K(e): probability at most ⌈m/2⌉/m. For the recursion:
the alive set and the components are functions of the cell assignment
only, and given the cell assignment the order inside each cell is still
uniform; so every subproblem is again a uniformly random instance.
Correctness is the standard G(M) = G(M|L) ∪ G((M/L)|H), plus the fact
that deleting a loop or a coloop of a minor does not change the minor on
the remaining labels. Expected work Σ_j m (1/2 + o(1))^j = O(m). ∎

The same argument with 2^j cells gives P(e alive at level j) ≤ 2^{−j}
(**proved**).

**Measured** (cost = one unit per label per split; true selection cost is
a constant factor more). Random order, n = 8192:

| family | alive per level | cost / n |
|---|---|---|
| random binary, rank n/2 | 8192, 6177, 3089, 1544, 772, 386, … | 2.51 |
| direct sum of random binary blocks of 64 | 8192, 2940, 1466, 735, 321, 76, 0 | 1.68 |
| band width 2 | 8192, 4040, 1803, 479, 46, 0 | 1.78 |
| band width 16 | 8192, 3874, 1937, 967, 481, 214, … | 1.93 |
| rank-16 dense half ⊕ corank-16 half | 8191, 4096, 2048, 1024, … | 2.00 |

This answers the earlier question "arbitrary matroid, uniformly random
weights" with a three-line algorithm. I have not checked whether the
parent thread already recorded an equivalent statement.

## 3. Every order: an instance-sensitive bound

**Theorem B (sketched, not proved).** Replace the median by a uniformly
random pivot of the component. The algorithm is exact on every order, and
its expected number of comparisons is O(Σ_e (1 + log(n / Δ(e)))).

Sketch. A label stays alive as long as its partner is in its cell
(Lemma 1; the partner of e in a cell minor is the same label as in M as
long as it lies in the cell, because loops and coloops removed on the way
do not change closures of the rest). So e dies at the latest when a pivot
falls between e and its partner. The quicksort calculation gives
O(1 + log(m/Δ)) expected rounds in a component of size m. What is not
written out: the component-wise recursion with different pivots per
component, and the exact form of the quicksort bound when the component
shrinks by pruning as well as by splitting. Confidence that the statement
is true: about 85 %.

**Measured.** Median-pivot cost against the bound, n = 8192:

| instance | Σ log2(n/Δ) / n | split cost / n |
|---|---|---|
| random binary, random order | 2.45 | 2.51 |
| blocks of 64, order aligned with the blocks | 9.05 | 1.77 |
| band w = 2, aligned, shuffle radius 16 | 10.88 | 7.88 |
| band w = 2, aligned, radii 2, 4, 16, 256 by stretch | 10.41 | 7.42 |
| band w = 16, aligned, shuffle radius 128 | 8.29 | 7.27 |

The bound is loose when components are small (blocks: the component-wise
median makes the relevant gap relative to the component, not to n).

**Corollary C (sketched; follows from Corollary 2 and the repair
theorem).** If for some J the gap profile satisfies Σ_{j<J} A_j = O(n) and
A_J = O(n/P), the optimum is found in expected O(n). Random orders have
A_j ≈ n/2^j. The open case is therefore exactly: a constant fraction of
labels whose partner is within n/2^{ω(1)} places.

## 4. What failed

**Cell predictors on aligned orders (measured).** Band matroid [I | A]
with column j of A supported on rows j−w..j+w, labels interleaved, order
equal to the label order perturbed by a local shuffle. n = 8192, w = 2,
radius 16: alive mass per level 8192, 8131, 8073, 7941, 7694, 7240, 6393,
5031, 3423, …; a public-order guess inside the alive components is wrong
on 2912, 2902, 2882, 2848, 2764, … labels. So after any constant number
of levels about a third of all labels are wrong: Θ(n) errors, not n/P.
With w = 16 and radius 128 the alive mass is still 7068 of 8192 after six
levels and the components stay larger than 32 labels.

These instances are not hard in themselves: the band structure is public
and has circuits of bounded size, so a local (Borůvka-style) method that
compares structural neighbours would settle them. They defeat only
predictors that are oblivious to local structure. I did not implement a
local method.

**Nested matroids (measured, `explore_predict_alive.py`).** With H homes
of equal size and "earlier homes lighter" every label stays alive until
the cells are as small as the homes (2048 of 2048 alive for 4 levels at
H = 16, for 7 levels at H = 128), then nothing is alive. Again the hidden
scale is public (the homes), and a median inside each home settles it.

**Karger sampling as a predictor (not measured; from the earlier
calculation).** In the balanced case the sample optimum certifies almost
nothing: the certain-out labels number |S| − rank(S), which is about zero
for dense matroids of rank n/2. No progress.

**A bug worth recording.** The first version of `explore_predict_alive.py`
represented a contraction by cancelling only the leading pivot bit, which
is not a canonical coset representative, and undercounted alive labels
(for example 862 instead of 1002 at level 1 for blocks of 8). Fixed; all
numbers in this file come from the corrected scripts.

## 5. The obstruction question

**No counting obstruction (proved, trivial).** G is one of at most 2^n
subsets, so n bits determine it; O(n) comparisons can carry that. An
information argument about the posterior of G can never show that O(n)
comparisons leave many errors.

**The strong form is the open lower bound (proved, trivial).** If every
O(n)-comparison procedure left Ω(n/P) expected errors on some
distribution, then no exact expected-O(n) algorithm exists, since an exact
algorithm is a predictor with zero errors. So obstruction (b) is at least
as hard as a superlinear lower bound, which `LOWER_BOUND.md` found no
route to. Nothing here contradicts any known result.

**Why a hidden-alignment distribution is hard to build (conjectured).**
By §3 a hard order needs many small gaps: most labels must have their
partner close in the order. A partner shares a circuit and a cocircuit
with the label, so small gaps force the order to follow the matroid's
flag structure. To hide that alignment from the algorithm the matroid
would need many indistinguishable alignments, i.e. a lot of symmetry
together with a rich family of balanced flats at every scale. The
symmetric dense matroids I tried do not have such flats: on a random
binary matroid of rank n/2, the three adversarial orders tried (basis
first, basis last, basis interleaved with the rest) have the same gap
histogram as a random order (about n/2^{j} labels with gap below n/2^j)
and split cost 1.0 n, 2.0 n, 1.0 n at n = 8192 (**measured**). Heuristic
reason: a flat of rank ρ holds about n·2^{ρ−r} labels, so prefixes with
both large rank and large nullity only exist within O(log n) of the top.

## 6. Candidate statements to hand to Codex

1. Lemma 1 (partner characterisation of alive labels). Short, exact,
   formalisable. Confidence: proved; machine-checked on instances.
2. Theorem A (random order ⇒ expected linear, any matroid). Confidence in
   the statement 95 %; the proof above needs only the rounding made
   explicit.
3. Theorem B (expected O(Σ_e (1 + log(n/Δ(e)))) on every order).
   Confidence 85 %; the proof is not written.
4. The reduction that remains: handle, in O(1) amortised comparisons each,
   the labels whose partner lies within n/2^{ω(1)} places. Measured hard
   cases for the split all have public local structure; the missing piece
   is a local rule that works without bounded circuit size. I have no
   candidate for it. Confidence that this reduction is the right framing:
   moderate (60 %); it may simply restate the difficulty.
