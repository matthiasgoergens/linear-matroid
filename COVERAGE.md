# Coverage map: where a hard instance could still hide

Compiled on 26 December 2026 on branch `wild-labels`, at `main`
81f8605. It lists the instance families used as barriers in this
repository, what each defeats, and which note solves it in expected
O(n) comparisons on every order without a prepared object.

**Provenance and limits.** Read in full: STATUS, THEORY, OPEN_PROBLEMS,
CYCLIC_FLATS, FOR_CODEX §92–§121, BINARY_PADDING, EXCHANGE_BOUNDARY,
PIVOT_LOAD, SPARSE_BINARY, MEDIAN_REPAIR. About 35 further notes were
read only in their first 30–130 lines; entries marked *idx* rest on a
STATUS index line alone. README and roughly 550 notes are unread, so
"none" means "none found", not "none exists". Corrections welcome.

"L!" = a note gives expected O(n) on every order with no prepared
object.

## Families

| Family | Defeats | Linear solver on every order |
|---|---|---|
| Pair staircase, nested matroids, UNION_BARRIER nested | fresh-charge pivots (PIVOTS); cut/cycle/pivot trichotomy (FOR_CODEX §92); schedule Pd, measured about n log n (§118); projection unions (UNION_BARRIER) | L!, deterministic 35n (DIRECT, LAMINAR) |
| Balanced quota trees | single-pivot solver, Θ(n min(h, log n)) (PIVOTS); PRICE_SPAN and JOINT_SPLITS bills (*idx*) | L! (DIRECT) |
| K copies of U(s/2,s) in block order; U(r,2r) | early-committed pivot plans (PIVOT_COST); global pivot plus fixed chains (CYCLIC_FLATS §5); HALVING_STALL | L!, selection per summand (THEORY) |
| Lifted pairs | basis-nomination oracles, Θ(n) rounds (PAIR_ORACLE); fixed sampling laws (PAIR_KERNEL) | L!, two selections (PAIR_ORACLE) |
| Symmetric pair-rank table (PAIR_KERNEL §3); padding wrappers (UNIFORM_WINDOW, BINARY_PADDING second half) | rank tables on pair unions; girth, cogirth and expansion tests | none: the residual is an arbitrary matroid, so these are reductions |
| Padded and block staircases (BINARY_PADDING) | quantile cells; small circuits and cocircuits; separations; partition filter; Pd (§118); split width about √N (§120); unions (§121) | none on all orders; the hostile order alone by EXCHANGE_BOUNDARY, since the improving graph at the identity basis is a matching |
| PIVOT_LOAD packets | cut-load hierarchies after c√N global pivots | none; one local rank pivot per packet works only when the packet order is public |
| Dense random binary; COVERS/LOCAL family | local-optimum clients (LOCAL); cocycle rounds (SPARSE_BINARY lemma 3); richness (BORUVKA) | L!, one global rank pivot (UPPER §1) |
| 3-sparse binary, r = n/2, and stalled children | cocycle rounds; majority menu decays (§110–§114); hidden width Θ(r) (§116); improving matching about full rank (§99); split width Ω(n) plausible (§120) | none proved; measured 4–5n (§95, §117) |
| Block sums of sparse blocks (§117) | Pd, +0.7n per doubling | bounded blocks trivial; growing blocks reduce to the row above |
| Banded binary, band s (§19) | pivots and peeling | none for s = n^ε; bounded s by MINORS (*idx*) |
| K_s; expanders; planar tree/apex instances (ROUTE_BARRIER, DUAL_BARRIER, SIBLING_ORDER, INDUCED_GRAPH, EXPANDER_RANGE) | SPLIT_WIDTH Ω(s); flat-list menus; tree cost | L!, graphic |
| Butterfly networks | fixed-radius prediction graphs (BUTTERFLY) | L! claimed via the frame algorithm (BUTTERFLY; MINORS unread) |
| Hidden translation (SHIFT_PAIRS, HIDDEN_EXTREMA, FOURIER_SWITCH, EXTREMA_SHADOW) | one-batch prediction Ω(n²); adaptive extrema; fixed trees | none; only the planted distribution |
| Cube mixtures (BATCH_BARRIER, CUBE_ENTROPY) | bounded rounds; fixed graphs | none; O(n) on average under the prior |
| Reed–Muller affine orders (AFFINE_ORDER) | bounded-depth posterior learning | none; promised orders cost about log² n |
| Binary expanders (BRANCH_BARRIER, MENU_BARRIER) | fixed or low-advice laminar projections | none; uniform orders only (the SPARSE_NOISE variant is L!) |
| Twin packets (TWIN_CUTS) | cut reports plus bounded circuit moves, Ω(n log log n) | none; a chain scan verifies the planted optimum (§94) |
| Shuffled and recursive packets (SHUFFLE_BARRIER, PACKET_TREE) | whole-block and hierarchy bills | L! (SCALE_REPAIR, per the PACKET_TREE update) |
| Pentagon powers (JOINT_PRICE) | fractional contraction covers | none; one extra comparison per target on the transcript |
| CUT_BARRIER, CHANNEL_MARGINAL quota matroid, RELEASE_FOLD width-four example | reporting and accounting bills | L! (nested or graphic; two selections; constant size) |

## Residual: what an instance must have to escape everything

A pair (matroid, order) escaping every positive result needs all of:

- **Balanced, tight prefixes.** Two disjoint bases with every prefix
  rank within εn of half its size (THEORY, FLAT_PREFIX); equivalently
  the order follows a fine chain of cyclic flats, so pivots are blunt
  (CYCLIC_FLATS Theorem 2). This must recur in the minors of the
  recursion.
- **No small structure.** Fractional circuit and cocircuit packings
  o(m) on balanced minors (BORUVKA); rank-sized subsets of nullity
  ω(n/(log n log log n)) (UPPER).
- **No decomposition.** λ large on all cuts, split width above log n on
  every tree (§120), not a d-fold union (§121).
- **No small laminar cover.** The chain is not public and the cyclic
  flats met are not covered by O(1) laminar families (CHAIN_PIVOTS,
  TWO_RANKS); MEDIAN_REPAIR's t is unbounded.
- **Dense improving graphs.** At every basis obtainable in O(n)
  comparisons the improving graph has unbounded treewidth and no n^α
  separators (EXCHANGE_BOUNDARY), with matching about equal to rank
  (PIVOT_DESCENT).
- **Unbounded paired minors and hidden width at least three**
  (PAIR_STAIR, RELEASE_FOLD).

Achieved together so far:

- The padded staircase has tight prefixes, expansion, large girth and
  cogirth and no union structure. It fails on the improving graph (a
  matching), and its chain is public.
- 3-sparse binary has non-public structure, full-rank improving
  matchings and width Θ(r), but pivots stay sharp wherever small
  structure is absent (§102, §117).
- Padding gives girth, cogirth and expansion for free around any core.

**No known example:** a core that is pivot-blunt at every scale and
also has a dense improving graph at every cheap basis, on a chain that
is not public.

A candidate was tested and failed to be one: a blurred poset staircase
[I | I+N], N a DAG of in-degree 2, order = topological index plus
Gaussian noise σ (t = 100 pairs, 3 seeds). One-pivot yield and cut
width of the improving graph were 0.010 and 1 at σ = 0; 0.02–0.03 and
6–8 at σ = 4; 0.06–0.10 and 15–21 at σ = 16; 0.20–0.24 and 49–56 for a
random order. Bluntness and density trade off and never coincided.
The test is tiny and the orders heuristic. An untested candidate: an
elongation or lift of such a staircase over an expanding poset with
block size 1 ≪ g ≪ log n.

**Sharpening (FOR_CODEX §123).** If a basis B spans every cyclic flat
Z(A_p) on the order's chain ("adapted"), the improving graph has
pathwidth at most 2 max_p s(A_p), so blunt orders are sparse at adapted
bases; a transversal of a complete pair chain is adapted to all pair
chains at once. On the k×k grid every spanning tree misses some
gap-4 sweep chain by (k−1)/4, so a comparison-free adapted basis need
not exist, although Borůvka removes the deficit there. The residual is
therefore a family with fine chains whose adaptation deficit is large
for every public basis and cannot be removed in O(n) comparisons.
The pathwidth bound uses that the flats Z(A_p) are nested (they are,
since A_p minus its coloops only grows); its combinatorial
core is formalised in LinearMatroid/AdaptedBasis.lean with adaptedness
as a hypothesis (§124). The other statements are proved by hand only.

## Positive results with the weakest hypotheses, and the missing step

1. PARTIAL_STEP: certify q/k winners on two bases of size q in O(q).
   Missing: any constant k on tight orders.
2. FLAT_PREFIX with NOISY: noisy partial prediction on two bases with
   prefix excess at most εN. Missing: that predictor.
3. SQUARE_REPAIR / PREDICT: a rank-sized guess with at most n/24
   expected misses, fresh on every minor. Missing: a cheap guess.
4. BORUVKA Corollary 4: a solver for balanced matroids with all
   cocircuits larger than a constant. Missing: a per-level bill that is
   a constant fraction of m.
5. MEDIAN_REPAIR: O(n) comparisons choosing a laminar family with
   E log(t+2) = O(1). On hostile sparse residuals t is about m/20
   (§105).
6. EXCHANGE_BOUNDARY: a basis whose improving graph has bounded
   treewidth or small separators.
7. SWAP_COMPONENTS conjecture: equivalent to the goal; BATCH_BARRIER
   shows it needs unbounded adaptivity.

## Update, 27 December 2026

**New linear class: bounded packing height** (BINARY_PACKING,
LAMINAR_OBSTRUCTIONS; audited in FOR_CODEX §151, no error found,
comparison bounds inherited from SEAL, PRICE_CHAIN and PREDICT). A
minor-closed class has bounded height iff it omits some fan, some
laminar matroid and the dual of some laminar matroid; then exact
expected O(n) comparisons, with a tower-type constant. For binary
matroids excluding a fan suffices. The class is incomparable with the
laminar and transversal classes and contains no general graphic
matroids. It does not touch the residual above: the 3-sparse binary
family has width Θ(r), hence large fan minors.

**Robust matching at fixed bases is closed as a route** (FOR_CODEX
§140, §143, §150). The loss from one exception at the old bases is
unbounded in graphic matroids (Γ_m: d/3 + 1) and for exceptions whose
cocircuit has 4 elements (Δ_m). It is 1 when the circuit or cocircuit
has at most 2 elements and at most 2 when it has 3. Statements true
for all binary matroids of rank ≤ 6 failed at rank 9 twice; sampling
never found either counterexample.

**New classes from the 27 December batch** (audits in FOR_CODEX
§157, §158, §160; no error found, confidence 70–90%, comparison bounds
partly inherited):

- Overlapping unions of arbitrary bounded-size matroids with linear
  total incidence, and sparse networks of bounded-width submodular
  tables (ROUTE_TIMES, UNION_ROUTES). Expected linear. Uses inversion
  pairs, not symmetric exchanges, so M(K₄) operands are fine.
- Typical random triangular binary matrices, on every order
  (FREE_MERGE). Expected linear. Needs a public chain of flats.
- Fixed layouts with aggregate paired width ≤ Cn/log^(1+δ) t per
  scale (DELAY_PACKS). Deterministic linear.

None reaches the residual: 3-sparse binary has paired width Θ(n) on
every layout and free-product defect about 0.02 n at the root, and
large connected binary matroids are not unions of small ones.

**Conjecture W** (FOR_CODEX §155, §156): comparison depth is monotone
in the weak order. No violation among all 248,072 comparable pairs of
matroids on ≤ 8 elements; proved for degenerations, for rank and
corank ≤ 2, and relaxation raises depth by at most 1. It would give
D(M) ≤ D(U(r,n)) ≤ 3n for every matroid, hence also a linear decision
tree for minimum spanning trees, so it is either false or hard.
