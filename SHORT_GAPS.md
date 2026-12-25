# Short gaps: what is left after prices, cells and nominations

Exploration of the one input profile that no linear method in this
repository covers: a linear number of outsiders whose partner is close in
the weight order, with partners that are mutually unrelated. Both sides
were attacked. Neither a linear algorithm nor an obstruction came out.
What came out is a sharper description of the profile, three small
structural tools, one negative accounting result for the cell recursion,
and measurements on fifteen families plus Reed–Muller matroids showing
which method removes which family.

Every claim is tagged **proved**, **sketched**, **measured** or
**conjectured**, with a confidence where it is not a machine-checked
identity. "Checked" means asserted by `explore_short_gaps_checks.py` on
20,000 random binary matroids with 4 to 16 labels (all assertions pass).

Scripts (run with `nice uv run --with scipy python <script>`):

* `explore_short_gaps.py [n] [seed]` — partners, gaps, mutual pairs, exact
  width of the closure order, menu cost, before and after preparations.
  `explore_short_gaps.py n seed cells` sweeps the number of cells.
* `explore_short_gaps_boruvka.py [n ...]` — iterated nomination with public
  re-basing; `explore_short_gaps_boruvka.py sweep [n ...]` sweeps density.
* `explore_short_gaps_rm.py [m ...]` — Reed–Muller matroids under
  hyperplane-tree orders.
* `explore_short_gaps_checks.py [trials]` — the lemmas below.

## 0. Model

A matroid M on n labels is completely known. Every structural
computation is free, including enumeration of exponentially many objects.
The weights are distinct and unknown; only comparisons of two weights are
counted. The algorithm is Las Vegas: always correct, and the cost is the
expected number of comparisons on every fixed input (expectation over the
algorithm's coins only, worst case over orders). Target: O(n). Known:
O(n log log n) (`SPLIT_CODE.md`). No superlinear lower bound is known.
Nothing below changes either bound.

Notation. r(x) is the position of x, lightest first, from 1. G is the
optimum. For an outsider y that is not a loop, N(y) = C(G, y) − y is the
set of insiders exchangeable with y, a(y) its heaviest member (the
partner), Δ(y) = r(y) − r(a(y)). For an insider w that is not a coloop,
K(w) is the lightest outsider y with w ∈ N(y), and Δ(w) = r(K(w)) − r(w).
W = {a(y)} is the set of selected winners. A price vector is valid when
r(b) ≤ p(b) ≤ p(y) < r(y) on every exchange (b, y), which is (1) of
`PRICE_CHAIN.md`; any p(y) in I(y) = [r(a(y)), r(y) − 1], chosen
independently per outsider, is valid (`FOR_CODEX.md` §39).

## 1. Findings in brief

1. **Mutual pairs carry all the price information (proved, checked).**
   The partner map never increases gaps, every orbit ends in a pair
   (w, y) with a(y) = w and K(w) = y, and every other price can be copied
   from such a pair at a cost of O(n) bits in total. So the gap sum and
   the width in the menu bounds may be taken over mutual pairs only.
2. **Tight orders are exactly maximal chains of flats (proved,
   checked).** Moving every outsider to just behind its partner keeps G
   and all fundamental circuits. Hence the short-gap core of the problem
   is: the order lists a maximal chain of flats block by block, and the
   chain is not known.
3. **A basis adapted to the chain is certified by one set-minima call
   (proved, checked).** If a public basis meets every prefix flat of the
   chain in a spanning set, the minima of its fundamental cocircuits are
   exactly G. This removes every family whose chains share a public
   adapted basis (parallel pairs, ladder, hubs, all level constructions;
   the doubled cycle up to one pair), whatever the gaps and the antichain
   width. The chains themselves may be hidden: n/2 parallel pairs have
   (n/2)! chains and every transversal is adapted to all of them.
4. **Tolerating k exchanges per outsider widens the price interval to
   the (k+1)-st heaviest neighbour (interval statement proved and
   checked; algorithmic use sketched).** With k = 1 the scale code costs
   about 1.4 bits per label on parallel pairs, doubled cycle, ladder and
   hubs, with no local comparison at all.
5. **The cell recursion with local menus costs exactly the gap sum
   again (proved as accounting).** Cells of size n/θ save log θ menu
   bits per alive label and cost log θ comparisons per alive label.
   Section 4.3 says where log log n comes from and why per-cell widths
   do not remove it.
6. **No obstruction found (measured).** Every family built here is
   removed by one of: adapted public basis; few distinct partners
   (dense or expanding supports); small closure width; cells followed by
   nomination in the cell minors; window decomposition. The nearest
   miss is the self-dual Reed–Muller matroid under a random hyperplane
   tree: all gaps short at every scale, girth and cogirth √(2n), gap
   sum about n log₂ n, nominations stall, cells do nothing, k tolerated
   exchanges do nothing — and the closure order has width 3, 4, 7 at
   n = 128, 512, 2048, so the width menu costs about 0.3 bits per label.

## 2. Structure of short gaps

**Lemma 1 (partner chain; proved, checked).** Let y be an outsider,
w = a(y), y′ = K(w), w′ = a(y′). Then

    r(w) ≤ r(w′) < r(y′) ≤ r(y),      Δ(y′) ≤ Δ(w) ≤ Δ(y).

Proof. y is an outsider with w ∈ N(y) and y′ is the lightest such, so
r(y′) ≤ r(y). w ∈ N(y′) and w′ is the heaviest member of N(y′), so
r(w′) ≥ r(w). ∎

Iterating, the intervals [r(a(y)), r(y)] shrink until they repeat. They
repeat exactly at a **mutual pair**: a(y) = w and K(w) = y. So I(y)
contains I(y*) for some mutual pair (w*, y*), for every outsider y.

**Lemma 2 (what a mutual pair is; proved, checked).** For any outsider
y, in the contraction of all labels lighter than a(y) the label a(y) is
not a loop and y is parallel to it. If the pair is mutual, no label
strictly between them in the order is exchangeable with either. (The
first statement is the partner lemma of `PREDICTOR.md` with a cell
starting at a(y).)

**Lemma 3 (tight orders; proved, checked).** Call an order *tight* when
no member of G lies strictly between a(y) and y, for every outsider y.
Let g₁ < … < g_r be the members of G and Fᵢ = cl{g₁, …, gᵢ}.

* An order is tight exactly when it lists F₁, F₂ − F₁, …, F_r − F_{r−1}
  in this order (loops anywhere). Conversely, listing the blocks of any
  maximal chain of flats, each block in any internal order, is a tight
  order whose optimum is the set of block minima.
* *Tightening*: keep the relative order of G and put every outsider
  immediately behind its partner. This keeps G, every fundamental
  circuit and every partner, and makes every gap at most the block size.

Proof. Fᵢ − Fᵢ₋₁ consists of gᵢ and the outsiders y with a(y) = gᵢ,
because y ∈ Fᵢ exactly when C(G, y) − y ⊆ {g₁, …, gᵢ}. Tightness says
each of those outsiders comes before gᵢ₊₁. For the converse, the first
label of a block is independent of the earlier flat and every other
label of the block is in the closure of the flat and that first label.
After tightening, the labels before gᵢ all lie in Fᵢ₋₁, so greedy still
takes gᵢ, and every outsider still comes after the whole of its
fundamental circuit, so greedy still rejects it. ∎

Consequences. In a tight order the mutual pairs are (block minimum,
second label of the block), one per block with at least two labels, so
the number of mutual pairs equals |W|. The exchange graph of every
instance is the exchange graph of a tight instance. The gap-sum bound
says long gaps are cheap; tightening is the adversary's best reply, and
it costs the adversary nothing. So the unsolved profile can be stated
without mentioning gaps:

> the order lists a maximal chain of flats block by block, a linear
> number of blocks have at least two labels, and the algorithm does not
> know the chain.

## 3. Menus

**Proposition 4 (mutual-pair menu; proved given `PRICE_CHAIN.md`
§§1–3, prices machine-checked on every instance of every run).**
For w ∈ W let y_w be its lightest selector and J(w) = [r(w), r(y_w) − 1].

* Any choice q(w) ∈ J(w), with p(y) = q(a(y)) and p(b) the least price
  of a neighbour, is valid.
* If w is not in a mutual pair, then w′ = a(K(w)) is heavier than w and
  J(w′) ⊆ J(w). So q(w) may be copied from w′, and following the
  pointers every price is copied from a mutual pair.
* Consequently there is a public menu with

      log₂ L ≤ 7n + min( 2 Σ log₂(n / Δ(y)),  |W_mut| · log₂ width(W_mut) )

  where the sum and W_mut range over mutual pairs only, the width is
  that of the closure order of `PRICE_CHAIN.md` §4 restricted to W_mut,
  and the two codes may be mixed pair by pair (scale code for long
  pairs, width code for the short ones).

Proof. Validity: r(b) ≤ r(a(y)) ≤ q(a(y)) ≤ r(y_{a(y)}) − 1 ≤ r(y) − 1.
Nesting: K(w) has w in its neighbourhood, so r(w′) ≥ r(w); the lightest
selector of w′ is at most K(w), which is at most y_w because y_w has w
in its neighbourhood. Bits: G, the unary multiplicity code for a (n
bits, `PRICE_CHAIN.md` §4), the same code for K on W (the true K is the
unique assignment of least rank sum with its multiplicities), the set of
ranks of W_mut, then per pair either 2 log₂(n/Δ) + 3 bits or the choice
among fewer than width-many minimal elements. ∎

This sharpens the summary of §39: the only unsolved inputs have a linear
number of short-gap **mutual pairs** whose winners form a wide antichain.
Measured effect: on a band of width 2 with shuffle radius 16 the gap sum
falls from 7.0 to 3.8 bits per label, on the tightened random order of a
3-uniform hypergraph matroid from 6.7 to 2.2, on RM(5,11) from 9.0 to 2.7.
It does not change the order of growth on any family tried.

**Proposition 5 (k tolerated exchanges).** Let bₖ₊₁(y) be the (k+1)-st
heaviest member of N(y) and Δₖ(y) = r(y) − r(bₖ₊₁(y)), with
r(bₖ₊₁) = 0 when N(y) has at most k members.

* (**proved, checked**) Any p(y) ∈ [r(bₖ₊₁(y)), r(y) − 1], chosen
  independently per outsider, with p(b) the least p(y) over the y for
  which b is an unselected neighbour, satisfies (1) on every exchange
  except the k heaviest at each outsider. This extends the interval
  [min r(T_y), max r(T_y)] of `CIRCUIT_PRICES.md` §2 at both ends, and
  only the outsiders with Δₖ(y) < n/θ need the bounded-independence
  argument of its §1.
* (**sketched, 70 %**) Hence a menu with log₂ L ≤ O(n log 2k) +
  2 Σ_y log₂(n / Δₖ(y)), and by `CIRCUIT_PRICES.md` §§3–4 one step that
  shrinks the instance by an expected Ω(n / 4ᵏ) labels in
  O_k(n + Σ_y log(n/Δₖ(y))) comparisons. I did not re-derive §§3–4, and
  an exact algorithm needs the bound in every recursive child, which I
  did not examine.

Measured scale-code cost in bits per label (n = 512):

| family | k = 0 | k = 1 | k = 2 |
|---|---|---|---|
| parallel pairs | 9.00 | 1.42 | 1.42 |
| doubled cycle | 9.03 | 1.48 | 1.47 |
| ladder, light rungs | 5.99 | 0.93 | 0.65 |
| √n light hubs + pairs | 8.61 | 1.41 | 1.38 |
| 2-tree graph, growth order | 8.98 | 2.63 | 1.64 |
| 16 levels of pairs, dense | 9.00 | 4.94 | 4.64 |
| one pair per level, dense | 9.00 | 6.85 | 6.01 |
| band w = 2, shuffle 16 | 7.04 | 5.72 | 4.39 |
| RM(4,9), hyperplane tree | 7.25 | 5.93 | 5.56 |

So the first four "known easy examples" need no local comparison: one
tolerated exchange per outsider and the nomination rounds that
`CIRCUIT_PRICES.md` already contains dissolve them. The profile that
survives is **top-heavy circuits**: for every constant k, a linear number
of outsiders whose k+1 heaviest neighbours all lie within o(n) positions.

## 4. Preparations

### 4.1 Adapted bases

For a basis B put dᵢ(B) = i − |B ∩ Fᵢ| ≥ 0, the *deficit* at level i
(Fᵢ as in Lemma 3; this is defined for every order, tight or not). Call
level i *adapted* when dᵢ₋₁ = dᵢ = 0.

**Lemma 6 (proved, checked).** If level i is adapted, then gᵢ is the
lightest label of a fundamental cocircuit of B. In particular, if B has
exactly one label in every block Fᵢ − Fᵢ₋₁, the minima of the
fundamental cocircuits of B are exactly G, and one set-minima call
(expected O(n) comparisons, as cited in `THEORY.md`) certifies the whole
optimum.

Proof. Let bᵢ be the member of B in Fᵢ − Fᵢ₋₁. B ∩ Fᵢ₋₁ spans Fᵢ₋₁, so
no label of Fᵢ₋₁ has bᵢ in its fundamental circuit; the row of bᵢ lies
in E − Fᵢ₋₁, whose lightest label is gᵢ. B ∩ Fᵢ spans Fᵢ ∋ gᵢ, and
gᵢ ∉ Fᵢ₋₁, so the fundamental circuit of gᵢ contains bᵢ (or gᵢ = bᵢ).
Hence gᵢ is in the row and is its minimum. ∎

Remarks.

* Every certified winner can be contracted, so a procedure that finds,
  in O(n) expected comparisons on every minor and its dual, a basis with
  an expected δn adapted levels would give the linear bound. This is the
  open step of `NOMINATION.md` (its score with nothing suspended) with a
  structural sufficient condition attached. Conversely G is adapted
  everywhere, so nothing is lost.
* The basis "greedy for (quantile cell, then label id)" has deficit zero
  at every cell boundary. Section 5.3 measures how many levels inside a
  cell are adapted: it depends on the cell size, not on n.
* The hidden data is therefore not the order but the chain, and only up
  to the bases adapted to it. A family of orders is easy as soon as one
  public basis is adapted to most levels of most of its chains.

### 4.2 Low-rank perturbation

**Lemma 7 (proved, checked).** For any set L of labels,
G(M / L) ⊆ G(M) − L ⊆ G(M \ L), and the outer sets differ in at most
r(L) labels. So solving M / L and M \ L decides all but at most 2|L|
labels, and the rest is a minor on at most 2|L| labels.

Proof. A label is in the optimum exactly when it is not spanned by the
lighter labels; contracting L adds spanners and deleting L removes them.
|G(M \ L)| − |G(M / L)| = r(E − L) − r(E) + r(L) ≤ r(L). ∎

This removes hubs whenever |L| = O(n / log n) and the two minors are
easy. It is a tool, not a recursion: two calls of size n − |L| do not
shrink.

### 4.3 What the cell recursion costs, and where log log n reappears

Cut the order into θ cells per level for J levels (cells of size
n/θʲ at level j). By the partner lemma a label is alive at level j
exactly when its partner is in its level-j cell, and inside a cell the
optimum, the partners and the fundamental circuits restricted to the
cell are those of the cell minor. Run the price predictor in every
level-J cell minor with its own menu and local ranks.

**Accounting (proved, given the partner lemma and Proposition 4).**

* Splitting only the alive labels costs log₂ θ comparisons per alive
  label per level.
* The scale code in a cell of size m costs 2 log₂(m/Δ) bits for a pair
  of gap Δ: each level saves 2 log₂ θ bits per alive pair.
* Total, up to constants: Σ_e min(J log θ, log(n/Δ(e))) comparisons for
  splitting plus Σ over pairs alive at level J of log(n θ⁻ᴶ / Δ). Every
  label with gap Δ pays Θ(log(n/Δ)) whatever J is. The only gains are
  that the menu side charges one polarity and mutual pairs only, while
  the splitting side charges every alive label of both polarities. The
  recursion is `PREDICTOR.md` Theorem B again; it has no log log n in it
  at all, only the gap sum.

**Where log log n comes from (sketched, 70 %; I did not re-derive the
counting of `SPLIT_CODE.md` for a depth cap).** `SPLIT_CODE.md` does not
pay for positions. With sorted anchors it buys the splitting of all
labels through all levels for the entropy of the transcript, and that
entropy is O(n) plus, per forest edge, the *depth at which the edge is
cut*: log₂(H+1) bits with H ≈ log₂ n levels. `CUT_BARRIER.md` shows this
is forced when the cuts are reported. If the client stops at depth J the
same count gives 5n + n log₂(J+1). So

    cost(J) = O(n log(J+1)) + (menu cost of the level-J cell minors),

and constant J is exactly the statement that the short-gap problem at
scale n/2ᴶ remains. The log log n appears when a constant fraction of
labels lies in cell minors whose menus stay expensive down to cells of
size n·2^(−(log n)^Ω(1)).

**Does the width argument per cell remove it? No (proved for the
accounting, by example).** Cell minors are matroids, so the width code
applies inside each cell, and an antichain inside a cell is an antichain
of M. But the width of a cell can be proportional to its size: for
blocks of parallel pairs, and for the level constructions of Section 5,
the width inside a cell of s labels is about s/2 (measured: 16 cells at
n = 512 leave width 16 = n/32 per cell on parallel pairs, hubs and the
16-level family). Then the per-cell width code costs log₂(s/2) bits per
pair, the same as the scale code, and J levels of cells again trade
log θ bits for log θ comparisons. The mixture helps exactly when the
width drops to O(1) at constant depth, which is the hypothesis of
`PRICE_CHAIN.md` localised and nothing more.

What does change the picture inside a cell is that **contraction creates
small circuits that M does not have** (Lemma 2: every outsider is
parallel to its partner after contracting the lighter labels). A cell
minor of a tight order is therefore locally simple at small scales, and
one nomination phase on a public basis of the cell minor resolves it.
Section 5.3 measures this: the residue is a function of the cell size,
so it buys nothing asymptotically, but it is the reason every "D_t on
top of a contraction" construction below is harmless.

## 5. Measurements

Binary matroids, one seed unless stated. "Menu bits" is the hybrid of
Proposition 4 without the additive 7n. A preparation is modelled by the
inequalities it certifies; afterwards only exchanges of G not implied by
the transcript remain, and partners, mutual pairs and widths are
recomputed on that unresolved graph, the decoder being allowed the
transcript. Widths are exact (Dilworth by bipartite matching).
Set-extrema calls are counted as passes; the naive comparison counts
printed by the scripts are not the cost of the set-maxima algorithm.

### 5.1 Families and what removes them (n = 512, seed 1)

Columns: outsiders with gap < n/16 out of all outsiders; menu bits per
label with no preparation; width of the closure order on mutual winners;
unresolved outsiders after two nomination rounds on the public basis
(`nom`); after 16 cells plus one nomination phase in each cell minor
(`cellnom`); phases and passes of iterated nomination until the minor is
empty.

| family | short / all | menu bits/n | width | nom | cellnom | phases, passes |
|---|---|---|---|---|---|---|
| parallel pairs | 256/256 | 4.00 | 256 | 0 | 0 | 1, 2.0 |
| doubled cycle | 257/257 | 3.98 | 254 | 1 | 0 | 2, 2.5 |
| ladder, light rungs | 170/170 | 2.46 | 170 | 0 | 0 | 1, 2.0 |
| √n light hubs + pairs | 245/245 | 3.80 | 245 | 0 | 0 | 1, 2.0 |
| 16 levels of pairs, fan-in half | 256/256 | 2.00 | 16 | 0 | 0 | 1, 2.0 |
| one pair per level, fan-in half | 256/256 | 1.00 | 4 | 0 | 0 | 1, 2.0 |
| 16 levels of pairs, fan-in 3 | 256/256 | 2.38 | 27 | 0 | 0 | 1, 2.0 |
| band w = 2, shuffle 16 | 256/256 | 1.21 | 32 | 61 | 21 | 3, 2.5 |
| band w = 16, shuffle 64 | 198/256 | 0.18 | 3 | 124 | 11 | 6, 4.7 |
| random binary, tightened random order | 129/256 | 0.00 | 1 | 238 | 12 | 19, 17.2 |
| 3-hypergraph, growth order | 254/254 | 3.00 | 66 | 0 | 0 | 1, 2.0 |
| 3-hypergraph, tightened random order | 236/254 | 0.56 | 23 | 186 | 18 | 7, 4.9 |
| 2-tree graph, growth order | 255/255 | 3.53 | 135 | 0 | 0 | 1, 2.0 |
| 2-tree graph, tightened random order | 255/255 | 1.97 | 96 | 54 | 4 | 3, 2.5 |

"Levels" families: pair i is (bᵢ, bᵢ + a sum of bⱼ of lower levels), the
order lists the levels, pairs adjacent, pair blocks permuted inside a
level, the two labels of a pair in random order; the public basis {bᵢ}
differs from G in about half its labels. "3-hypergraph": vertex u arrives
with two columns of weight three, {u, a, b} and {u, c, d}, on earlier
vertices; non-graphic, column weight three. The last column comes from
`explore_short_gaps_boruvka.py`, which draws its own instances of the
same families. A second seed at n = 512 and a run at n = 1024 agree with
every qualitative statement below; the widths of the wide families
double from n = 512 to 1024 (16-level dense 16 → 32, band w = 2 32 → 63,
2-tree tightened 96 → 170).

Reading.

* In rows 1–7, 11, 13 the public basis is adapted to every chain of the
  family (Lemma 6; in the doubled cycle up to the pair it omits, which
  costs a second phase) and one phase certifies everything, although
  the menus are wide (width up to n/2) and every gap is short. The
  antichain width and the gap sum say nothing about these inputs.
* For the dense level families the closure width equals the number of
  pairs per level (16 = n/32; 64 at n = 2048), not O(1): the closure
  order is total across levels only. A family of chains on such a
  matroid without a common adapted basis would defeat the width menu
  as well. I know no such family: every order built here keeps the
  public pairs {bᵢ, yᵢ} as blocks.
* The width of the closure order can be far below the largest induced
  matching of the exchange graph, which is what the preparation target
  of `PRICE_CHAIN.md` asks to bound: a greedy induced matching among the
  short mutual pairs has 35 edges against width 27 on the sparse
  16-level family, and after 16 cells 241 against 16 on parallel pairs
  (the decoder may use the transcript). An antichain gives an induced
  matching, not conversely. The width relative to the transcript is the
  right quantity; it is still linear in the cell size.
* Tightened random orders (rows 8–10, 12, 14) are not adapted to the
  public basis. Two nomination rounds leave a residue; iterating with
  re-basing finishes in a bounded number of passes on the sparse
  families and stalls on the dense one, where the menu is free.

### 5.2 Iterated nomination against n, and the density sweep

Passes until the minor is empty (each phase is one set-minima and one
set-maxima call over the fundamental cocircuits and circuits of a public
basis of the current minor; certified winners are contracted, certified
losers deleted; all certifications asserted correct):

| family | n = 512 | 1024 | 2048 | 4096 |
|---|---|---|---|---|
| band w = 2, shuffle 16 | 2.54 | 2.47 | 2.50 | 2.52 |
| 2-tree, tightened random | 2.45 | 2.45 | 2.47 | 2.44 |
| 3-hypergraph, tightened random | 4.86 | 6.16 | 5.49 | 5.70 |
| band w = 16, shuffle 64 | 4.72 | 5.52 | 5.21 | 6.45 |
| random binary, tightened random | 17.2 | 33.6 | > 55.9 (cap, 4 labels left) | > 82 (cap, 1540 left) |

Random columns of weight w on n/2 rows, tightened random order
(W₀ = distinct partners, menu₀ = menu bits per label with no
preparation, menu₂ = after two phases):

| columns | n | W₀ | menu₀ | menu₂ | passes |
|---|---|---|---|---|---|
| weight 2 (multigraph) | 512 / 2048 | 87 / 322 | 0.88 / 1.11 | 0.09 / 0.25 | 3.9 / 5.0 |
| weight 3 | 512 / 2048 | 32 / 74 | 0.24 / 0.20 | 0.08 / 0.10 | 10.9 / 26.9 |
| weight 4 | 512 / 2048 | 12 / 31 | 0.02 / 0.06 | 0.00 / 0.03 | 15.1 / 42.8 |
| weight 8 | 512 / 2048 | 9 / 9 | 0.02 / 0.00 | 0.02 / 0.00 | 17.6 / 54.9 |
| weight 3 in a band of 8 rows | 512 / 2048 | 79 / 337 | 0.69 / 1.13 | 0.32 / 0.58 | 5.4 / 5.2 |
| weight 3 in a band of 32 rows | 512 / 2048 | 32 / 156 | 0.23 / 0.43 | 0.06 / 0.26 | 8.0 / 11.7 |
| weight 3 in a band of 128 rows | 512 / 2048 | 33 / 91 | 0.25 / 0.25 | 0.15 / 0.12 | 8.5 / 15.6 |

Reading (**measured**, two sizes, one seed; **conjectured** as stated).

* Expanding supports (weight ≥ 3, no band): the number of distinct
  partners is sublinear (0.063n, then 0.036n at weight 3) and the menu is
  free; nominations stall. Reason, heuristic: a prefix flat of rank i
  holds about i labels until i is close to the rank, so every tight
  order has almost all its non-singleton blocks at the very top, where
  the contraction is unbalanced and sampling applies. Chains with
  nullity at every scale need local density.
* Local density in a sparse representation means small separations
  (bands) or hubs. With a band of fixed width the nominations finish in
  O(1) passes and the menu grows like log n; with a wider band both
  degrade (band of 32 rows: passes 8.0 → 11.7 and menu 0.23 → 0.43 from
  n = 512 to 2048). No single method of the three is linear across the
  sweep. The band has path-width about its width s, so decomposition
  into windows of O(s) columns applies (`FOR_CODEX.md` §19) and inside a
  window the matroid is the expanding case. I did not implement the
  decomposition; that the combination is linear is **conjectured**
  (60 %).
* This is the same trade-off as `FOR_CODEX.md` §17 and §19, with menus
  in place of cells: I found no density at which nothing applies.

### 5.3 Cells followed by nomination in the cell minors

Fraction of outsiders with an unresolved exchange after θ cells and one
nomination phase on the public basis of each cell minor (greedy by label
id), n = 2048:

| family | θ = 1 | 4 | 16 | 64 | 256 |
|---|---|---|---|---|---|
| band w = 2, shuffle 16 | 0.101 | 0.100 | 0.085 | 0.063 | 0.009 |
| band w = 16, shuffle 64 | 0.391 | 0.364 | 0.286 | 0.039 | 0.001 |
| random binary, tightened random | 0.998 | 0.394 | 0.041 | 0.006 | 0.000 |
| 3-hypergraph, tightened random | 0.982 | 0.463 | 0.169 | 0.023 | 0.000 |
| 2-tree, tightened random | 0.259 | 0.055 | 0.017 | 0.004 | 0.000 |
| RM(5,11), hyperplane tree | — | 0.996 | 0.959 | 0.638 | 0.101 |
| RM(4,9), hyperplane tree (n = 512) | — | 0.957 | 0.613 | 0.137 | 0.000 |

At n = 512 with 16 cells every one of the fifteen families of 5.1 is
left with at most 21 unresolved outsiders of about 256 and width 1. That
is an effect of the cell size (32 labels), not a theorem: for RM the
residue at cells of 32 labels is 0.61 at n = 512 and 0.64 at n = 2048,
and at cells of 8 labels 0.14 and 0.10. So this preparation costs
n log(n / s) for the cell size s at which the family becomes locally
simple, and only the constant differs between families.

### 5.4 Reed–Muller matroids under hyperplane trees

M is the column matroid of RM(r, m) with m odd and r = (m−1)/2: n = 2ᵐ,
rank n/2, self-dual, girth = cogirth = 2^((m+1)/2) = √(2n), affine group
acting on the labels. The connectivity of a hyperplane cut is
binom(m−1, r) ≈ n/√(2πm), for example 70 at n = 512 (computed from the
dimensions of RM(r, m−1), not by machine; other balanced cuts not
examined).

Order: choose a random affine hyperplane, list it first, recurse in both
halves with fresh hyperplanes. By the Plotkin decomposition the cell
minor after k second-half steps among J is RM(r − k, m − J), so a label
is alive until its path has r+1 ones or r+1 zeros (**proved**; the
script asserts that the optimum predicted from the paths equals greedy,
and that every partner lies in the predicted cell). Every label stays
alive for more than m/2 levels: all gaps are below √(2n), and most
are far shorter.

| | n = 128 | 512 | 2048 |
|---|---|---|---|
| outsider gap: median / 90 % / max | 3 / 9 / 15 | 3 / 14 / 31 | 4 / 20 / 63 |
| median fundamental circuit | 28 | 104 | 420 |
| scale code, bits per label, k = 0 / 1 / 2 | 5.6 / 4.3 / 3.9 | 7.3 / 5.9 / 5.6 | 9.0 / 7.6 / 7.3 |
| mutual pairs | 20 | 70 | 252 |
| width of their closure order | 3 | 4 | 7 |
| menu bits per label | 0.25 | 0.27 | 0.35 |
| unresolved outsiders after `nom` | 55/64 | 244/256 | 1008/1024 |
| unresolved after 16 cells | 28/64 | 225/256 | 1024/1024 |
| iterated nomination, passes | 4.9 | 8.8 | 17.4 |

Reading. This family has every property that `FOR_CODEX.md` §17 asked of
a counterexample to the three exits (large girth and cogirth, no small
separation that I can see, tight at every scale), and in addition it is
not adapted to any public basis and its circuits are top-heavy. It
defeats the gap sum (about n(log₂ n − 2) bits), k tolerated exchanges,
cells, cells with local nomination, and nominations (passes roughly
double when n quadruples). It does **not** defeat the width menu:
the closure order of the mutual winners is nearly a chain, because the
fundamental circuits are large and pass through many selected winners.
Whether the width stays bounded or grows like m is not decided by three
sizes; if it grows like m the width menu costs n log log n here too,
with a constant near 0.12.

Two caveats that make this a test and not a barrier. The family has
only about 3n bits of entropy (one hyperplane per cell; a comparison
excludes a quarter of the candidate hyperplanes of the two labels'
common cell, so the whole tree can be learnt in O(n) comparisons by a
specialised algorithm), so it cannot be a lower-bound distribution, and
the list of all hyperplane trees is itself a menu with log₂ L ≈ 3n.
And the width was measured on one seed.

## 6. Obstruction attempts, and why each fails

1. **Hidden levels of pairs (hierarchical ladder).** K levels, each a
   set of pairs that are parallel modulo the lower levels, dense or
   sparse coupling. Short gaps, width n/(2K) per level, connected, full
   connectivity in the dense version (λ(Fᵢ) = min(i, r − i) for
   generic couplings; not machine-checked). Fails because the pairs are
   public: every chain of the family has the same blocks in a different
   order, so one label per pair is a public basis adapted to all of
   them (Lemma 6): one pass. What would be needed is a matroid in which
   the mate of a label depends on the chain.
2. **D_t on top of a contraction.** Take any D_t minor M / C \ D, list C
   first, then the t pairs in arbitrary order. Width t, large circuits,
   no local comparison in M. Fails against cells: every cell above C has
   the pairs as parallel classes of its cell minor (`cellnom` leaves 0
   on hubs and on the level families). Making it survive cells needs the
   same structure at every scale, which is attempt 1.
3. **Sparse non-graphic supports** (column weight three, no star
   cover). Expanding: few distinct partners. Banded: decomposable.
   Grown by degree-two vertices and ordered by growth: a common adapted
   basis. See 5.2.
4. **Dense random.** Seven or eight distinct partners; width 1.
5. **Reed–Muller with hyperplane trees.** Section 5.4: defeats
   everything except the width menu, and has linear entropy.
6. **Adapting `CUT_BARRIER.md` (sketched, 75 %).** The barrier needs the
   optimum to be public: it charges the destination of each satellite,
   log d bits, while membership is fixed by the pool. If membership is
   made to depend on the direction of travel, one comparison of the
   satellite with a resident of its home decides it. I found no variant
   in which the expensive datum (which neighbour) is needed for
   membership. I did not search systematically.
7. **Adapting `HALVING_STALL.md` (sketched, 80 %).** The stall lives on
   U(m², 2m²) and on a truncated partition matroid, both solved by
   selection, and concerns adversarial histories, not inputs. Its own
   closing remark already notes that a fixed guess is within n^(3/4) of
   every candidate.

What an obstruction must have, collected from the failures (each item is
a consequence of a proved lemma or a measured exit):

* a linear number of non-singleton blocks in the chain (Lemma 3), with
  top-heavy circuits in both polarities (Proposition 5);
* exponentially many chains, 2^ω(n), with different blocks, and no
  basis found in O(n) comparisons that is adapted to a linear number of
  levels (Lemma 6); in particular no public basis and no "cell, then
  id" basis at constant θ;
* window minors (Fⱼ / Fᵢ) that are connected, without small
  separations, and of closure width growing with the window, for windows
  of every size from n down to n^Ω(1) (Sections 4.3, 5.3);
* girth and cogirth ω(1) in those window minors, not only in M
  (Lemma 2 says contraction makes pairs parallel; the windows must not
  see it).

RM has the first and fourth properties, the third except for the width,
and 2^(3n) chains in which the mate of a label does depend on the chain.
The dense level families have the width, but a common adapted basis.
Graphs have chain-dependent mates too (in a 2-tree the two edges that
arrive with a vertex depend on the elimination order), and there the
vertex stars do the work.

## 7. The sharpest open statements

**A (algorithm side; equivalent to the main question).** Is there δ > 0
and a procedure with O(n) expected comparisons that, on every matroid of
rank at least n/2 and every order, outputs a basis B with an expected
δn adapted levels (dᵢ₋₁(B) = dᵢ(B) = 0), or does so for the dual? By
Lemma 6 the adapted winners are certified by one set-minima call and
contracted; G is adapted everywhere. The data say: "cell, then id"
bases are adapted on a fraction that depends on the cell size only, so
the missing idea must choose B from the matroid's structure, not from
quantiles.

**B (the tight promise problem).** Let the order be promised to list a
maximal chain of flats of M block by block. Find the set of block
minima in O(n) expected comparisons, for every matroid. By Lemma 3 this
contains every exchange graph, and by the gap-sum bound its complement
(long gaps) is linear. I do not know whether B is formally equivalent to
the main question (tightening is not available to an algorithm), and I
have no algorithm for B that uses the promise. Confidence that B
captures the difficulty: 65 %.

**C (obstruction side, concrete).** Does every tight order of the
self-dual Reed–Muller matroid have closure width (of the mutual
winners, inside every window minor of at least n^ε labels) at most
polylog n? A positive answer would explain why symmetric large-girth
matroids are easy for prices. A negative answer, with 2^ω(n) such
orders, would be the first input known to me that defeats the gap sum,
the width menu, cells, nominations and decomposition at once.

## 8. Not verified

* Proposition 5's algorithmic consequence rests on `CIRCUIT_PRICES.md`
  §§3–4 as written; only the interval statement was proved and checked.
* The depth-capped count 5n + n log₂(J+1) for `SPLIT_CODE.md` was read
  off its statement, not re-derived.
* All preparations are modelled by the inequalities they must certify
  (extreme against the other members of the set). A real set-maxima
  run certifies at least these; whether it costs O(n) comparisons for
  the families used here relies on the citation in `THEORY.md`.
* "Unresolved" is measured at the true optimum G. It is what the menu
  argument needs, but an algorithm does not see it.
* Window decomposition of banded matroids was not implemented.
* Connectivity of RM was computed for hyperplane cuts only.
* Most rows are one seed; the largest sizes are n = 4096 for nominations
  and n = 2048 elsewhere. Nothing here distinguishes n from
  n log log n numerically, and no such claim is made.
* `explore_short_gaps.py` was run completely at n = 512 (two seeds) and
  n = 1024; at n = 2048 only the first five families of 5.1 finished
  (the dense families take more than ten minutes each). The table in
  5.1 is the n = 512, seed 1 run.
* In the level families the label ids of the public basis happen to make
  the "greedy by id" basis of every cell minor adapted, so their
  `cellnom` zeros are not evidence; the tightened random orders and RM do
  not have this artefact.
