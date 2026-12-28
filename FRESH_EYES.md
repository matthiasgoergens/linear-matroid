# A third reader's assessment, 27 December 2026

Branch `mythos`, started from `wild-labels` at 2b456ef with `main` at
d74e06a in view. This is an assessment and a list of questions, not a
result. I read THEORY, UPPER, PREDICT, POSTERIOR, SPLIT_CODE, SEAL,
SHARED_PRICES, PACKING_DEPTH, UNORDERED_PRICES, ADAPTIVE_CHARGES,
AFFINE_ORDER, LOWER_BOUND and COVERAGE in full or nearly so, and
FOR_CODEX §166–§173. Everything else I know only from index lines.
Nothing here was checked by machine.

That paragraph describes the first six sections. Later sections add
measurements and small brute-force checks, each named where it is
used.

## 0. Summary, for a reader who wants only the outcome

No linear-comparison algorithm and no impossibility proof came out
of this file. What it does contain:

* **Proved by hand, with a brute-force check on small cases (§12).**
  On a tight order every loser must be compared with a cheaper label
  of its own block. For a fixed optimum the block partition is
  determined by the win counts, so a matroid has at most 4^n block
  partitions and this counting route gives only a linear lower bound.
* **Counts and corrections.** The hyperplane-tree orders on
  Reed–Muller matroids, on which every heuristic here does worst,
  number at most 2^(3n), so they are not a hard prior (§11). A claim
  in §1 about short certificates was wrong and is corrected there.
* **Negative measurements, binary matroids, mostly one seed.**
  Nomination from sample optima (§7), cheap reference bases and
  pruned hidden sets for SHORT_RELEASE and ROW_SKETCH (§10), and
  pivot quicksort with free reductions (§14) all grow with n on
  interleaved families.
* **A potential that works on every partial order of at most six
  labels and fails in general (§13).** Undetermined labels plus the
  logarithm of the number of candidate bases. The per-step claim is
  refuted by argument on projective-plane set maxima.
* **A checklist (§14)** of five properties a hard family of orders
  needs, with the cheap tool that wins when each fails. No known
  family has all five, and two of the properties seem to work
  against a third.

The open step is the same as on `main`: either a family with all
five properties, which a lower bound needs, or a way to pay for
pivots whose benefit arrives later without the log* tower.

## 1. Where I think the question stands

The best unconditional bound I can find in the notes is
O(n H log²(2H)) with H = 1 + log* n (FLOOD, as quoted in SEAL), and
O(n (1+h)²) for the packing depth h ≤ log* n (PACKING_DEPTH). The
README still says O(n log log n) in THEORY's summary line; that line
is stale.

**Lower bound.** I agree with LOWER_BOUND §1. The relevant count is
the number of certificate classes, not the size of a certificate or
of the answer. The orders with optimum G are exactly the linear
extensions of one poset P(G), in which each outsider lies above its
fundamental circuit, so all n! orders fall into at most 2^n poset
cones, one per basis, and a decision tree needs only that many kinds
of leaf. (An earlier version of this paragraph argued from
"certificates of n − 1 comparisons and an answer of n bits". That is
wrong: element distinctness has both and needs n log n comparisons,
because its certificates are the n! chains.) I know of no problem
whose inputs are covered by 2^O(n) poset cones for which a
superlinear bound is proved, randomised or deterministic: sorting
with partial information, local sorting and partial order production
are all within O(n) of the logarithm of the number of classes, and
deterministic set maxima, the nearest open case, has more classes
than that. A superlinear bound here would have to be an adversary
argument specific to one matroid family, and no counting or reduction
argument can give it. Confidence: about 85%.

**Upper bound.** I spent the session trying to find a route that does
not pass through the SEAL tower, and each one came back to the same
place. Section 2 says where; section 3 records the one small lemma
that survived.

## 2. What the tower is paying for

In SEAL the threshold a must be at least log m for one reason only:
the closed blocks need numeric prices, and assigning s ≤ m/(a+1)
trigger ranks to blocks costs s log s bits. PACKING_DEPTH replaces
s log s by a Kraft sum over simultaneously available blocks, which is
the right refinement, and the obstruction that remains is a direct
sum of many small closed blocks inside one minor.

Two observations about this, both of which Codex may already have.

**(a) At a = 1 the hidden description is the answer itself.** With
a = 1 every outsider that touches a still-present winner closes a
block, so the block of a winner b is the star of the lightest label
t(b) in its fundamental cocircuit. The description (G, forest,
triggers) is then exactly the pair (G, t): each winner together with
its replacement. So the family of SEAL descriptions interpolates
between "the optimum with its best exchanges" at a = 1, where no
numeric scale exists and the search problem is the original problem,
and "a numeric price per block" at a = log m, where PRICE_CHAIN can
search. The tower is the cost of having a common numeric scale on
which different hypotheses can be tested by one comparison. Any
argument that lowers a below log m has to replace that scale, not
shorten the code.

**(b) One test per label per level is a floor for this method.** Each
level certifies its crossing arcs by comparing each incident label
with a price. On a family where every label has crossing arcs at
every level (PACKING_LAMINAR appears to be one) this is n comparisons
per level whatever the code length. So no improvement of the codes in
SHARED_PRICES, FLOOD or DENSE_SEAL can go below n H. To reach O(n)
either the number of labels that need a test must fall geometrically
with the level, or levels must be merged.

Question for Codex: is there a version of the price search in which a
label whose level-i block is already predicted with small error is
excused from the level-i test? The error accounting in SEAL (1) adds
the levels, so excusing a constant fraction per level would need the
excused labels' errors to be charged to the levels below.

## 3. A bound on comparisons that are informative about a short latent

Fix a matroid and any distribution on strict orders. Let Λ be any
function of the order with H(Λ) ≤ Cn; for instance Λ = G, or
Λ = (G, s, t) where s gives the dearest label of each fundamental
circuit and t the cheapest label of each fundamental cocircuit. (That
(G, s, t) takes at most 2^O(n) values is the counting behind the
set-maxima bound; I have not written the count out.)

Call a comparison ι-informative at a history if its outcome has
mutual information at least ι with Λ given that history.

**Lemma.** Any adaptive strategy makes at most Cn/ι ι-informative
comparisons in expectation.

Proof. The chain rule gives
∑ₜ I(Oₜ ; Λ | O₁,…,Oₜ₋₁) = I(O ; Λ) ≤ H(Λ), and each ι-informative
step contributes at least ι to the left side. With a random stopping
time, sum over t the expectation of the indicator that step t is
reached times the conditional information. ∎

A sufficient condition: the pair is comparable in the certificate
poset of Λ with posterior probability at least q and the outcome has
probability in [c, 1 − c]; then ι ≥ h(c) − (1 − q). With Λ = G and
comparability in the exchange poset P(G), q = 0.9 and c = 0.3 give
ι ≥ 0.78.

This is trivial, and READ_DIVERGENCE or POSTERIOR may contain it.
I record it because it separates two currencies that the halving
notes mix. A comparison is affordable for one of two reasons: it is
informative about a latent with O(n) bits, or it is one of O(n)
"structural" comparisons that remove a label from a role it can
hold once, as in a tournament for a maximum. HALVING_STALL and
AFFINE_ORDER are both states with no informative comparison for
Λ = G. In the affine family the right latent is the flag, which has
only about log² n bits, and every comparison is 1-informative about
it. In a tournament no comparison is informative and all are
structural.

**What a stall looks like (sketch, not checked).** Suppose
0.3 ≤ pₑ ≤ 0.7. For two independent posterior optima G ∋ e and
G′ ∌ e, symmetric exchange gives f with f in the fundamental
cocircuit D(G, e) and in the fundamental circuit C(G′, e). So the
random sets D = D(G, e) and C = C(G′, e) always meet. If no pair
(e, f) is informative, every f is rare in D or rare in C. When f is
common in C and rare in D, the label e loses by being above a whole
set Q and wins by being below one member of Q whose identity is
spread: e is being compared with the maximum of Q. The dual case is a
minimum. For n labels these are n extremum queries on n keys, which
set maxima answers in O(n) comparisons in total. The third case, rare
in both, I could not classify; AFFINE_ORDER lives there.

**Conjecture (two currencies).** There are absolute constants such
that at every history with ∑ pₓ(1 − pₓ) > n/192, one of the following
is available: a comparison that is ι-informative about some latent
fixed in advance with O(n) bits; or a batch of extremum queries of
cost k that settles Ω(k) labels. This would imply the linear bound by
PREDICT. It is not obviously weaker than POSTERIOR (1), and the
choice of latent "fixed in advance" is where the content is.

## 4. Things I tried that are already in the notes

So that nobody repeats them: block selection has no good set on the
self-dual Reed–Muller matroids (every large set meets some minimum
codeword in a vanishing fraction), which is AFFINE_ORDER's family;
bounded-degree comparison graphs certify o(n) labels there for the
same reason; predicting from a random minor at rate p costs up to
2(1 − p)n errors and no recursion closes; incremental insertion in
random arrival order changes the basis only O(R) times but needs the
sorted order of the departures; and covering all orders by 2^O(n)
ordered partitions fails on direct sums, which is PACKING_DEPTH's
obstruction seen from the other side.

## 5. The log H in SHARED_PRICES is not a coding artefact

An attempt to reach O(n H), written down because it fails for a
reason that a better code cannot repair. Pencil only.

SHARED_PRICES §3 pays for descent by flipping each child bit with
probability 2^(−c). Unchanged labels cost O(2^(−c) V) with V = O(nH),
which forces c ≈ log₂ H and then b ≥ 4c. The obvious repair is to
replace independent flips by a code for the flip set of each call:
k flips among m labels cost about k log₂(em/k) bits, and nothing
when k = 0 up to a per-call header of O(log m) bits, which sums to
a small multiple of n above the cutoff.

This does not help. Per call k ≤ 2(r + t) for the call's unresolved
rows r and exceptions t. Ignoring t, by concavity

    Σ_calls 2r log₂(em/2r) ≤ 2R log₂(eV/2R),

with equality when every call at every level has the same fraction
of unresolved rows. The account then reads

    bR ≤ (1 + D) n + 2R log₂(eV/2R),

which for R = ρn gives ρ (b − 2 log₂(eH/2ρ)) ≤ 1 + D. This bounds ρ
only when b exceeds 2 log₂ H. So the logarithm is the entropy of
*which level* each of a linear number of errors sits on, and it is
present for any code. To remove it one needs a reason why a record
cannot be slightly wrong independently at each of H levels: either
unresolved rows at different levels of the same record must be
charged to each other, or the final miss count must be bounded by
something smaller than the sum R over levels. The bound "final
missed winners ≤ R + T" adds the levels, and I do not know whether
the sum can be attained.

Question: is there an order and a matroid on which the tracked
record has Ω(n / log H) unresolved rows on each of Ω(H) levels while
its top-level forecast is perfect? If not, the proof of that is the
missing lemma for O(n H).

## 6. After reading FLOOD and CHAIN_PROBE: the floor is n H log H, not n H

Section 2(b) and FOR_CODEX §177(a) guessed that the price methods
could at best reach n·H. Having now read the row search, I think the
natural floor of the scheme is higher, and that SHARED_PRICES with
D = O(1) already sits on it. Pencil only.

A row search with b probes per label leaves the tracked record
unresolved on a 2^(−Θ(b)) fraction of rows at no net cost: in the
account of section 5 a call with r unresolved rows out of m has net
reward b r − 2r log₂(em/2r), which is negative exactly when
r < (e/2) m 2^(−b/2), whatever code is used for the corrections. So
each level can leak a fraction ε = 2^(−Θ(b)) of its labels as misses,
the misses of (1) in SEAL add over levels, and with all n labels
present on each of H levels the cheapest way to keep Σ εᵢ below a
constant costs

    Σᵢ n log₂(1/εᵢ) ≥ n H log₂ H        (equal εᵢ, by convexity).

So within "additive misses, every label probed on every level" the
bound n H log₂ H is forced, and three things could go below it:

1. misses that do not add: a label unresolved at level i is
   harmless unless something further happens below it;
2. labels that leave the recursion early, so that the levels are not
   all of size n;
3. repairing the leak of each level before descending. The cover Z
   of the chosen candidate is public and small, and all crossing
   arcs incident to Z can be tested directly by one set-maxima
   instance in O(m) expected comparisons. This certifies or refutes
   the *chosen* candidate's doubtful arcs, but the bound on |Z|
   comes from the hidden plan, whose doubtful arcs are different and
   stay untested, so I could not turn it into a smaller miss bound.
   Applying PREDICT repair at every level instead multiplies the
   cost by a constant per level, which is worse.

Item 3 is the one I would look at: is there a selection rule under
which testing the public cover of the current best candidate either
finishes the split exactly or removes a constant fraction of the
record mass? If so the per-level leak disappears and b can be a
constant, giving O(n H).

## 7. Measured: the optimum of a random sample is not an adapted basis

SHORT_GAPS statement A asks for a basis adapted to a linear number of
levels of the hidden chain, found in O(n) comparisons. A candidate
not tried there: sample the labels at rate p, solve the restriction
recursively, extend its optimum to a basis, nominate once on that
basis, and recurse on what is left. The recursion is linear only if
p plus the residual fraction stays below 1. `explore_sample_basis.py`
measures this on binary matroids, every certification checked against
greedy, one seed.

Residual fraction of the top call, and total nomination work over the
whole recursion divided by n:

| family | n | p = 0 (random basis) | p = 0.75 | p = 0.9 |
|---|---|---|---|---|
| Reed–Muller, hyperplane tree | 128 | 0.88, 3.5 | 0.39, 13.4 | 0.05, 27.5 |
| | 512 | 0.97, 9.3 | 0.38, 28.6 | 0.08, 78.1 |
| | 2048 | — | — | 0.24, 227.3 |
| random binary, tightened | 128 | 0.93, 5.5 | 0.52, 18.0 | — |
| | 512 | 0.97, 13.5 | 0.61, 52.6 | 0.45, 137.5 |
| weight 3, tightened | 512 | 0.83, 6.5 | 0.41, 23.4 | 0.33, 66.0 |
| weight 2 (graphic), tightened | 512 | 0.55, 2.1 | 0.19, 6.5 | 0.09, 15.4 |

Reading. **Negative.** On the Reed–Muller family p + residual is
below 1 at p = 0.9 for n = 128 and 512 (0.95, 0.98) but not at
n = 2048 (1.14), and the work per label roughly triples each time n
quadruples at every rate, the same growth as nomination on a random
basis and with a larger constant. On dense random matroids the
residual is close to the Karger bound rank/(pn) and nothing more is
gained. So the sample optimum is adapted to many levels only while
the sample misses few blocks; the deficit it accumulates is repaired
too slowly, as a random walk without drift would be. The missing
idea in statement A is still missing.

## 8. Measured: a search for orders that defeat the width menu on Reed–Muller

SHORT_GAPS statement C asks whether some order of the self-dual
Reed–Muller matroid makes the width menu expensive; only random
hyperplane trees were measured there. `explore_wide_orders.py`
hill-climbs over all orders (move one label), maximising the hybrid
menu cost of SHORT_GAPS Proposition 4. One seed.

| n | start | steps | menu bits per label | width | mutual pairs |
|---|---|---|---|---|---|
| 32 | hyperplane tree | 3000 | 0.00 → 0.44 | 1 → 5 | 6 |
| 128 | hyperplane tree | 4000 | 0.16 → 0.44 | 2 → 7 | 20 |
| 128 | random order | 4000 | 0.00 → 0.42 | 1 → 9 | 4 → 17 |
| 512 | hyperplane tree | 2500 | 0.27 → 0.32 | 4 → 5 | 70 |
| 512 | random order | 2500 | 0.00 → 0.03 | 1 → 3 | 4 → 11 |

Reading. **Inconclusive, leaning negative.** At 128 labels the search
finds orders with width near half the number of mutual pairs, so the
width 2 to 7 of hyperplane trees is not a property of the matroid.
But the cost found never exceeds 0.44 bits per label, it is capped by
the number of mutual pairs (about n/6 to n/7 in every order found),
and at 512 labels the search with this budget hardly moves. Nothing
here grows with n. Iterated nomination finishes on every order found
(passes 4 to 14). No obstruction.

**Follow-up to section 7: several nomination rounds per call.** With
`ROUNDS=k` the script repeats the nomination k times per call,
re-basing on the surviving basis labels, before recursing. This
removes most of the residual but not the growth. Work per label
(Reed–Muller hyperplane tree; random binary tightened):

| rounds, p | n = 128 | 512 | 2048 |
|---|---|---|---|
| 4, p = 0.9 | 9.9; 10.2 | 16.3; 24.8 | 40.3; — |
| 4, p = 0.75 | 5.9; 7.0 | 10.9; 15.5 | 27.0; — |
| unlimited, p = 0.75 | 5.9; 6.7 | 8.5; 11.4 | — |
| unlimited, p = 0.5 | 4.1; 5.6 | 7.5; 10.9 | — |
| unlimited, p = 0 (no sample) | 2.9; 4.2 | 6.4; 9.3 | — |

With unlimited rounds this is the iterated nomination of SHORT_GAPS
§5.2, and seeding its basis with a sample optimum only adds the cost
of the sample: the growth with n is the same and the constant is
larger. Still negative.

## 9. Literature check (27 December 2026)

Three web searches for a published answer in this model. None found.

* Zadeh, "Lowerbound for Minimum Spanning Tree", arXiv 2611.40522
  (30 November 2026, revised 9 December). Same model as here but
  deterministic: topology known, unlimited free computation, only
  weight comparisons counted. Read by a subagent: abstract and
  sections 1 to 2 verbatim, the rest only as an extracted summary.
  Verbatim: some 5-regular graphs of large girth need more than
  1.641m comparisons, by counting leaves over hierarchies of balanced
  cuts; an upper bound for all graphs built on the Khanna–Putterman–
  Song certificate; and from the abstract, "some rationally
  representable matroid on m elements requires more than 1.99m weight
  comparisons". Unverified summary: the matroid bound is
  2m − 2 − 4 log₂(m+1) by a counting argument, and the paper says
  that extending its upper bound to general matroids "would require a
  further argument". No superlinear bound and no general upper bound
  is claimed.
* Set maxima: the deterministic complexity for general set systems is
  still reported open, with no lower bound beyond linear (Banerjee
  and Richards, arXiv 1811.02676, revised 2021). Consistent with
  LOWER_BOUND §2.
* Karger, "Random sampling and greedy sparsification for matroid
  optimization problems", Math. Programming 1998: reduces finding to
  verifying by sampling. This is the recursion that is critical in
  the balanced case (section 7).

So the published state agrees with the repository: linear lower
bounds with improving constants, nothing superlinear, and no linear
upper bound beyond graphic and cographic matroids.

## 10. Measured: explanation lengths of SHORT_RELEASE for cheap bases

SHORT_RELEASE.md (main, 71b8a7d) derives the linear bound from a
basis B, found in O(q) comparisons, with a hidden X ⊆ B of linear
size whose contraction minor has winners with short explanations
d_y on average. `explore_short_explanations.py` measures d_y exactly
up to 4 for the simplest hidden set X = B, on binary matroids, one
seed. Columns: fraction of winners with d = 1, fraction with d ≥ 5,
and an upper bound on the mean of d from fundamental circuits.

| family | basis | n = 128 | n = 512 |
|---|---|---|---|
| Reed–Muller, hyperplane tree | random | 0.55, 0.30, 8.4 | 0.61, 0.27, 27.8 |
| | sample optimum, p = 0.75 | 0.78, 0.09, 2.1 | 0.79, 0.15, 6.5 |
| | 16 cells, random inside | 0.88, 0.00, 1.2 | 0.77, 0.13, 2.3 |
| random binary, tightened | random | 0.58, 0.33, 9.5 | 0.51, 0.45, 43.5 |
| | sample optimum, p = 0.75 | 0.78, 0.19, 5.1 | 0.78, 0.21, 19.7 |
| | 16 cells, random inside | 0.98, 0.00, 1.0 | 0.98, 0.01, 1.1 |
| weight 3, tightened | random | 0.67, 0.23, 5.4 | 0.56, 0.41, 28.9 |

Reading. **Not satisfied by these bases with X = B, as far as this
measures.** For a basis chosen without information about the order,
d = 1 happens almost only when the winner is itself in B; the
fraction with d ≥ 5 does not fall with n and the circuit bound on
the mean grows about fourfold from 128 to 512. The cell basis is
good only while its cells are tiny (8 labels at n = 128), and on the
Reed–Muller tree its long fraction rises from 0.00 to 0.13 when the
cells grow to 32 labels. Limits: the exact value is capped at 4, so
the true mean for long explanations is not known, and other hidden
sets X were not searched.

Two remarks (pencil).

* With X the set of basis labels that no outsider undercuts in its
  fundamental circuit, X is the optimum of M/(B − X), every winner
  explains itself, and (1) of SHORT_RELEASE reduces to "one
  nomination on B certifies δq of its labels", the quantity of
  section 7. So the new condition gains only through winners outside
  B with short explanations.
* For a tight order a winner has d = 1 whenever B meets its block.
  When B misses the block, the explanation must reach the next
  surplus of B above it, so the lengths are the excursions of the
  deficit i − |B ∩ Fᵢ|. A basis that does not know the chain has no
  drift in this walk, which predicts mean length of order the square
  root of the scale on which B is balanced. Contracting a doubly hit
  block does not help: besides its own winner it removes the winner
  at the level where the sum of the two labels lands, not at the
  missed block.

**Follow-up to section 10: hidden set X = B ∩ G.** Contracting the
basis labels that lose (`explore_short_explanations.py hidden`)
gives |X| ≈ q/2 for a random basis and shorter explanations at
n = 128, but the growth is the same. Fraction with d ≥ 5 and the
circuit bound on the mean:

| family | basis | n = 128 | n = 512 |
|---|---|---|---|
| Reed–Muller, hyperplane tree | random | 0.25, 3.9 | 0.35, 19.3 |
| | sample optimum, p = 0.75 | 0.04, 1.6 | 0.13, 4.9 |
| | 16 cells, random inside | 0.00, 1.1 | 0.08, 1.9 |
| random binary, tightened | random | 0.29, 5.0 | 0.42, 20.4 |
| | sample optimum, p = 0.75 | 0.17, 4.0 | 0.24, 15.9 |

So neither hidden set rescues a basis chosen without information
about the order; the long fraction rises with n in every row.

**Robustness check for section 10.** A local search over hidden sets
X inside a fixed random basis (toggle one label, reward winners with
d ≤ 4, penalise longer ones threefold, 400 steps, n = 128, scratch
script not kept) did not remove the long explanations: starting from
X = B ∩ G the long share went from 0.21 to 0.15 on the Reed–Muller
hyperplane tree and from 0.25 to 0.23 on random binary tightened;
starting from X = B it stayed at 0.21 and 0.38. Single toggles cannot
remove a winner whose shortest explanation has several labels, so
this is a weak search, and 128 labels say nothing about growth.

**Pruned hidden sets (`explore_short_explanations.py prune`).** The
hidden set is free in the analysis, so a fairer test of the
SHORT_RELEASE and ROW_SKETCH criteria lets it shrink. Start from
X = B ∩ G; for every winner of M / (B − X) whose explanation is longer
than 4, contract the latest label of its circuit in X; repeat until no
long explanation is left. The mean explanation is then at most 2.1
everywhere, so only the surviving share |X|/q matters. One seed,
binary matroids.

| family, basis | n = 128 | 256 | 512 |
|---|---|---|---|
| random binary tightened, random basis | 0.14 | 0.11 | 0.06 |
| random binary tightened, 75% sample optimum | 0.31 | 0.09 | 0.04 |
| RM hyperplane tree, random basis | 0.17 | – | 0.04 |
| RM hyperplane tree, 75% sample optimum | 0.53 | – | 0.36 |
| RM hyperplane tree, 16 cells | 0.72 | – | 0.43 |
| weight 3 tightened, random basis | 0.38 | 0.22 | – |
| graph tightened, random basis | 0.57 | 0.51 | – |

For bases chosen without order information the share falls with n on
the dense families, roughly halving per fourfold n. This is one
greedy pruning rule, not the best hidden set, so it is evidence and
not a bound. Bases that use a constant number of comparisons per
label of order information (16 cells) keep a large share on random
binary matroids (0.92, 0.95, 0.95) but lose it on the Reed–Muller
tree, which is the family where every other route here also fails.

Robustness of the pruning result: contracting the earliest or the
middle label of the circuit instead of the latest (`PRUNE=earliest`,
`PRUNE=middle`), and a second seed for the bases (`SEED=11`; the
matroid and order are unchanged), give the same picture. Random
basis on random binary tightened: 0.25, 0.12, 0.05 (earliest) and
0.16, 0.09, 0.04 (middle, second seed) at n = 128, 256, 512. Random
basis on the Reed–Muller tree, second seed: 0.14 to 0.04; 16 cells
there: 0.73 to 0.42. All three rules are greedy and single-pass in
kind, so a cleverer hidden set is not excluded.

## 11. The hyperplane-tree family is not a hard prior

A correction to how the measurements above should be read. Every
experiment here fails worst on "Reed–Muller, hyperplane tree". That
family is generated by splitting the 2^m points by a random
hyperplane and recursing on both halves. A node whose points form an
affine space of dimension d has at most 2^(d+1) − 2 choices, and
there are 2^(m−d) such nodes, so the number of orders Γ satisfies

    log₂ Γ ≤ Σ_{d=1..m} 2^(m−d) (d+1) ≤ 3n.

Fredman (1976) sorts any order from a known set Γ with
log₂ Γ + 2n comparisons. So an algorithm told that the order comes
from this family finds the whole order, not just the basis, within
5n comparisons (confidence: high; it is a count plus a cited
theorem, and I have not run it).

Consequences.

* The growth I measured on this family shows that nomination, sample
  optima, cheap reference bases and pruned hidden sets are weak
  heuristics. It is no evidence that the problem is hard.
* The other families are "tightened" uniformly random orders. They
  have n log n bits of entropy but put nearly all losers at the end,
  and the 16-cell basis already agrees with the optimum on 95% of
  them.
* So none of my families satisfies what CHAIN_PROBE.md says a
  counterexample must do: hide the order of every linear-sized
  subsequence. A family that does, and on which the losers stay
  interleaved with the winners, is what a lower bound needs and what
  an algorithm should be tested on. I do not have one. Tight orders
  correspond to ordered bases, there are at most 2^n bases, so the
  superlinear entropy has to sit in order information that is
  irrelevant to the answer but cannot be skipped. Uniformly random
  orders show that it can sometimes be skipped (LAZY_PIVOTS).

## 12. A lower-bound route through block partitions, and why it stops at 2n bits

An attempt at impossibility that fails cleanly. Confidence in each
step: high; they are short written proofs, not machine-checked.

**Lemma (blockmates).** Let π be a tight order with flats
F_0 ⊂ F_1 ⊂ … ⊂ F_R and blocks F_i ∖ F_{i−1}. Any correct
algorithm run on π must directly compare every loser y with a
cheaper label of y's own block.

Proof. Let P be the transitive closure of the transcript. If P has
no relation y > w with w in y's block, move y to just before the
first label of its block. Relations y > z in P have z in an earlier
block and relations y < z have z later, so the new order extends P.
In it the labels before y are exactly F_{i−1}, which does not span
y, so y wins. The leaf would answer wrongly. A relation y > w in the
closure is a descending path of comparisons, all of whose labels lie
between w and y, hence in the block; its first step is the claimed
comparison. ∎

**Counting.** So at a leaf with comparison graph H on d edges, every
block of every tight order reaching the leaf is connected in H.
Partitions of the labels into H-connected blocks are encoded by a
parent pointer per label, so there are at most
∏(deg_H(v) + 1) ≤ (1 + 2d/n)^n of them. With 𝒫(M) the set of block
partitions of tight orders of M, any algorithm with expected d
comparisons therefore needs

    2d + n log₂(1 + 4d/n) ≥ log₂ |𝒫(M)| − 1.

A matroid with log |𝒫(M)| = ω(n) would settle the question in the
negative.

**Why none exists.** Fix the optimum G. A loser y lies in the block
of the π-largest label f(y) of its fundamental circuit C_y in G, so
the partition is the map f. Let c_u = |f⁻¹(u)| be the win counts.
For any assignment h with h(y) ∈ C_y the sum Σ_y rank_π(h(y)) equals
Σ_u c^h_u rank_π(u), and f is its unique maximiser. Hence two orders
with the same win counts have the same f. (Geometrically: f is a
vertex of the Minkowski sum of the simplices on the C_y, and a vertex
is determined by its coordinates.) Win counts are a composition of
n − R into R parts, so

    |𝒫(M)| ≤ (number of bases) · C(n−1, R−1) ≤ 4^n.

The route gives a linear lower bound and nothing more.

**What is left of it.** For a known basis G the tight orders split
into at most 2^n cones, the normal fan of that Minkowski sum, and
locating the cone is set maxima on the fundamental circuits. The
whole hidden structure of a tight order that a certificate must
pin down, the basis and the win counts, is at most 2n bits. This is
a sharper form of the cone remark in §1 and it agrees with
ROW_SKETCH's use of win counts. It does not say how to find those
2n bits in O(n) comparisons.

Check: `check_block_partitions.py` enumerates every tight order of
40 random binary matroids on 6 to 8 labels (84,100 tight orders) and
asserts both the sliding step of the lemma and that the basis with
its win counts determines the block partition. No failure. The
partitions are in fact far fewer than the (basis, counts) pairs on
these small cases.

**Relation to MATCHING_ADVICE.md.** Codex's packet construction
gives a menu of at most 2^n perfect matchings whose directions cost
Ω(n log* n) to predict when the matching is named only after the
comparisons. The count above says a single matroid's menu of block
partitions is also exponential and no larger, so counting cannot
separate the two. What does separate them, for a fixed basis G, is
the form of the pointer: the partner of a loser is the largest label
of a known set, and all those maxima cost O(n) expected comparisons
by randomised set maxima. So a matroid that embeds the packet
obstruction cannot do it over one basis; the basis itself would have
to change with the pointer bits at every level of the packet tree.
I tried to build such a matroid by hand for two levels and did not
find one: once the first-level pairs are parallel, the larger label
of each pair is deleted and the second-level pairing of the larger
labels no longer matters.

## 13. A potential for the candidate game, tested on small cases

The orders with optimum G are the linear extensions of the bipartite
poset Q_G (each label outside G above its fundamental circuit), so a
state of the algorithm is a partial order P with a set 𝒢(P) of bases
still possible, and the run ends when one is left. Pure halving on
|𝒢| fails: on a single circuit there are n candidates and each
comparison removes one. But there each comparison settles a label.
So try

    Φ(P) = (number of labels whose status is undetermined) + log₂ |𝒢(P)| ≤ 2n.

If every state had a comparison lowering Φ by a constant δ whichever
way it comes out, greedy on Φ would be a deterministic algorithm with
2n/δ comparisons.

**Measured** (`explore_potential.py`, `explore_potential_game.py`,
`exact_small.py`).

* Exhaustive over every partial order on 5 labels (4,231 states) and
  6 labels (130,023 states), for all uniform matroids, K4, six Fano
  points, a 6-circuit and 14 random binary matroids: every
  non-terminal state has a comparison with guaranteed drop at least
  log₂(4/3) = 0.415. The worst state is the empty one.
* Greedy against an adversary that always takes the smaller drop
  (not an optimal adversary), from the empty state:

  | matroid | n | comparisons | smallest drop met |
  |---|---|---|---|
  | U(4,8), U(5,10), U(6,12) | 8, 10, 12 | 1.62n, 1.80n, 2.00n | 0.47, 0.42, 0.41 |
  | extended Hamming [8,4] | 8 | 1.25n | 0.35 |
  | random binary, three each | 10, 12 | 0.8n to 1.2n | 0.35 to 1.6 |
  | 7 Fano points + 7 line labels | 14 | 1.43n | 0.29 |
  | PG(3,2), rank 4 | 15 | 1.47n | 0.21 |

**The per-step claim is false in general.** In a matroid with a
2-transitive automorphism group the first comparison removes a
fraction E|C|/(2n) of the candidates, where C is a fundamental
circuit of a random basis, and settles nothing. In the projective
geometry of rank r that is about r/(2n), which tends to zero; the
PG(3,2) row shows the start of the decay. The game is still short
there, so what fails is the step-by-step accounting, not obviously
the bound. A repaired potential needs a term that pays for the
bulk of labels that are almost surely losers (counting minimal and
maximal labels of P does it for the first tournament but can grow
again when a label is settled).

**Why I do not trust this route to be easy.** A per-step lemma for
any such potential gives a deterministic linear bound, and a tight
order over a known basis contains set maxima, whose deterministic
complexity has been open since Graham, Yao and Yao. A randomised
version, with expected drop, would be enough for the goal and does
not hit that wall. I have not found the right potential or a proof.
Small cases cannot show asymptotic behaviour; the table is a reason
to look, not evidence of linearity.

**Two follow-ups.**

*Repaired potential.* Φ* = Φ + (undetermined labels that are minimal
in P) + (undetermined labels that are maximal in P) ≤ 4n. It is
monotone, and comparing two minimal undetermined labels lowers it by
one, which pays for the tournament phase in which Φ stalls. With
`PHI=star` the greedy game gives smallest drop 1.415 on PG(3,2)
(was 0.206) and on the Fano set-maxima matroid (was 0.288), 0.485 on
U(6,12), with the same game lengths. I argued by hand that it also
survives a low-rank girth-5 example. I have no proof and no
counterexample; the states to attack are those with at most one
minimal and one maximal undetermined label, every circuit having
three maximal labels and every cocircuit three minimal ones.

*Exact cost against the potential* (`explore_potential_exact.py`).
For every partial order P on 5 and 6 labels I computed the exact
remaining minimax cost D(P). The largest ratio D(P)/Φ(P) over all
non-terminal states is 0.61 on 5 labels and 0.71 on 6 (U(2,6));
D(P)/Φ*(P) is at most 0.44 and 0.61. So on these sizes the
remaining cost never exceeds the potential. The ratio rose from 5
to 6 labels, and two sizes say nothing about a limit.

**Φ\* also fails step by step (argued, not computed).** Take the
set-maxima matroid of a projective plane of order q: the points X as
a basis and one label y_ℓ per line with circuit ℓ ∪ {y_ℓ}, so
n ≈ 2q² and lines have q + 1 points. Let P be the "broom": one label
below everything, one above everything, and nothing else compared.
No undetermined label is minimal or maximal, so the end terms are
spent. A candidate basis forces a relation between two points only
when one of them is the replaced maximum of their common line, which
is a fraction about 1/(2q) of the candidates; the same holds for a
point against a line label. No circuit has fewer than three maximal
labels, so nothing is settled. Hence every comparison lowers Φ\* by
O(1/q) on one of its outcomes. The broom is 2n comparisons from the
empty state and a sensible algorithm never goes there, so this
refutes the statement "every state has a good comparison", not
greedy from the empty state.

What the example shows is the usual difficulty in another guise.
In the broom no label is a useful pivot. After a knockout tournament
the champions of subtrees of about q labels are useful pivots, and
comparing two of them is balanced. Building pivots costs comparisons
whose payoff comes later, so a correct potential must credit partial
sorting up to a cap per label, and then pay again at the next finer
scale inside each cell. That is the recursion whose depth SEAL
brings down to log* n. The potential gives a clean way to state the
problem and to test small cases; it has not given a way round the
tower.

## 14. What a hard family of orders would have to look like

A synthesis of the negative results above, as a checklist. Each item
names the cheap tool that wins if the item fails. This is heuristic:
"wins" means the tool makes constant-fraction progress at linear
cost on the examples I looked at, not a theorem.

1. **Superlinear entropy on every linear-sized subsequence**
   (Codex, CHAIN_PROBE). Otherwise Fredman-style search over the
   family, or a sorted tenth, finishes in O(n).
2. **Interleaving.** Along the chain of prefix flats the density
   |F_i|/i stays bounded away from 1 and from n/R at every scale.
   Otherwise a pivot splits the labels so that one side consists of
   coloops of the restriction or loops of the contraction, and those
   drop out for free.
3. **Multi-scale circuits.** The fundamental circuit of a typical
   loser contains winners at every distance scale before it.
   Otherwise, after cutting into cells of some size m, the cell
   minors have circuits of bounded size and each loser costs O(1)
   comparisons (a parallel pair in the cell minor is the extreme
   case; this is the blockmate lemma of §12 used as an algorithm).
4. **Large girth and cogirth in the minors that arise.** Otherwise
   nomination on small circuits and cocircuits settles a constant
   fraction, as Borůvka does for graphs.
5. **Connectivity.** Otherwise the direct summands are solved
   separately.

| family | 1 | 2 | 3 | 4 | 5 | cheap tool that wins |
|---|---|---|---|---|---|---|
| uniformly random orders, tightened (random binary, RM) | yes | no | yes | yes | yes | one pivot; 16 cells match 95% |
| RM with hyperplane-tree orders | no (≤ 3n bits) | yes | yes | yes | yes | search over the family |
| Kruskal orders of a grid graph | yes | yes | partly | no | yes | Borůvka |
| direct sum of many "dyadic chains" (y_i = g_i + g_{i−1} + g_{i−3} + g_{i−7} + …), shuffled | yes | yes | yes | yes | no | decompose, then search each chain |
| one dyadic chain, or y_i = g_i + random subset of earlier g_j | no | yes | yes | yes | yes | the dense chain of flats is public; n/2 bits |

I know no family with all five. A lower bound needs one, and every
algorithmic idea in this file should be tested on one. A natural
place to look is binary matroids from codes whose distance and dual
distance both grow and which have local structure, for instance
products of self-dual Reed–Muller codes, where many different dense
chains of flats might coexist. I have not checked whether they do.

**A tension inside the checklist.** Items 2 and 4 pull against
item 1. With girth at least s the first s − 1 labels of any order all
win, so interleaving can only start at scale s, and from there on it
needs flats of rank i with about 2i labels at every larger scale.
In the examples with large girth and cogirth such dense flats are
rigid. In RM(r, m) they are point sets of affine subspaces, there
are only 2^O(m²) chains of subspaces, and refining each step
recursively, as the hyperplane tree does, adds O(n) bits in total.
The families that do have many dense chains get them from local
freedom (grid graphs, shuffled direct sums), and local structure
comes with small circuits or cocircuits or with a decomposition.
Truncating a direct sum restores connectivity and keeps the symmetry
but is undone by dropping the largest winner. So a tentative
conjecture: *in a matroid whose relevant minors have girth and
cogirth at least s, the interleaved tight orders carry O(n) bits
beyond scale s.* If that were true and the five tools could be made
robust, the checklist would become a proof of linearity; if false,
the witness is the hard family. I can prove neither direction.

**Measured support for items 2 and 3** (`explore_cell_peel.py`).
Pivot quicksort with free reductions: drop loops, take coloops, keep
the cheapest label of each parallel class, otherwise split by a
random pivot and recurse on restriction and contraction. Sound on
every input; answers asserted against greedy. Comparisons per label,
one seed:

| family | n = 128 | 512 | 2048 |
|---|---|---|---|
| random binary, random order | 5.1 | 4.2 | 3.7 |
| random binary, tightened | 4.7 | 3.1 | 3.1 |
| RM, random order | 3.0 | 2.6 | 1.8 |
| graph, tightened | 2.7 | 3.5 | 4.0 |
| weight 3 band 32, tightened | 3.3 | 3.0 | 6.5 |
| RM, hyperplane tree | 5.3 | 8.5 | 9.6 |
| dyadic chain, canonical tight order | 6.3 | 8.9 | 12.3 |
| random-prefix chain, canonical tight order | 5.9 | 8.3 | 10.5 |

The families without interleaving stay flat or fall. The three
interleaved ones grow by roughly three comparisons per fourfold n,
that is logarithmically, and parallel pairs account for only about
0.3 per label on them: the cell minors do not expose the blockmates
until the cells are small. The banded family turns upward once n is
much larger than its band. All three growing families fail item 1,
so they are easy for a search over the family; what the table shows
is that pivots and local reductions alone do not see that.

**Correction to item 4.** "Large girth and cogirth" is not the right
condition. A graph of degree s and girth s has both, and Borůvka
still works on it at linear cost, because its vertex stars are
cocircuits in which every label lies exactly twice: total size 2n,
however large s is. What blocks Borůvka is the absence of any family
of cocircuits of total size O(n) whose minima are Ω(R) distinct
labels, and dually for circuits and losers. With cogirth s that
needs total size Ω(Rs), so it is blocked only when the rank is
balanced, R = Θ(n); the high-degree graph escapes by having
R = 2n/s. Item 4 should read: *balanced rank, and no linear-sized
family of circuits or cocircuits with linearly many distinct
extremes, in the minors that arise.* Gluing balanced gadgets of
large girth and cogirth along a sparse graph by 2-sums gives local
freedom and keeps both large, but a 2-sum decomposes for the
optimisation as well (the basepoint stands for one bottleneck label
of the other side, found by two solves of that side), so it is no
harder than its gadgets. A hard family would need the same local
freedom with gluing of growing connectivity.

**The candidate potential does see the chain families.** Greedy on
Φ\* of §13 against the true canonical tight order
(`TRUTH=1 PHI=star explore_potential_game.py`), comparisons per label:

| family | n = 8 | 10 | 12 | 14 | 16 |
|---|---|---|---|---|---|
| dyadic chain | 0.88 | 1.10 | 1.08 | 1.14 | 1.25 |
| random-prefix chain | 0.88 | 0.70 | 1.17 | 0.86 | 1.31 |

That is close to the minimum n − 1 for a connected matroid, where
pivot quicksort with reductions already pays 6 per label at n = 128
and grows. The values creep upward (the n = 16 column is the
largest in both rows), so I cannot say whether they level off. The sizes are tiny and the greedy
rule needs every candidate basis, so this is no algorithm; it says
that counting candidates is one rule that handles a low-entropy
interleaved family without being told the family, which pivots and
local reductions cannot do.

**The checklist is missing an item, and a rigidity fact.**

*Rigidity.* Call a tight order perfectly interleaved if every block
is one winner followed by one loser. Then every win count is 1, and
by §12 the win counts determine the pairing. So for a fixed optimum
G **all perfectly interleaved tight orders have the same pairing**
of losers to winners; they differ only in the order of the blocks,
that is, they are the linear extensions of one poset P_G on G
(f(y) above the rest of the fundamental circuit of y). The same
holds for any prescribed block sizes.

*A family with all five properties that is easy.* Index G by a
k × k grid and let the loser y_{a,b} have fundamental circuit
g_{a,b}, g_{a−1,b}, g_{a,b−1}, together with g_{a−2^j,b} and
g_{a,b−2^j} for all j to make the circuits multi-scale. Every
filling of the grid in increasing order along rows and columns, with
y_{a,b} placed right after g_{a,b}, is a perfectly interleaved tight
order. There are as many as standard Young tableaux of a square,
about 2^((R/2) log₂ R), the matroid is connected and balanced, and
the fundamental circuits have total size Θ(R log R). So items 1 to 5
hold as I wrote them. But the optimum is the same public basis for
every order in the family, and verifying a guessed basis is set
maxima, O(n) expected comparisons. Swapping the roles of g and y
inside blocks hides the optimum but not the blocks, and then R
comparisons inside the public pairs find it.

*Item 0.* So the list needs, before everything else: **the pair
(optimum, pairing) must be unpredictable**: exponentially many
values, and no prediction computable from the matroid and O(n)
comparisons within n/96 of the optimum (the PREDICT threshold). By
§12 there are at most 4^n such pairs. The entropy of item 1 is then
entropy of the order given the pair, which the algorithm does not
need and must be unable to skip. In these terms a hard family is a
large set of pairs (G, f), each with a poset P_G of many linear
extensions, such that a label has many possible partners across the
family and finding the true one is what costs. I do not have one;
the grid has one pair, and local variations of it have partners
that can all be tried.

## 15. Rounds of short circuits priced by set maxima

An accounting point I had wrong in §7 and in item 4 of §14: finding
the heaviest label of each of n circuits costs O(n) expected
comparisons by randomised set maxima *whatever the circuit sizes*.
So a Borůvka-like round does not need short circuits or bounded
overlap for its cost; it needs the extremes to be many distinct
labels. `explore_circuit_rounds.py` takes for every remaining label
the shortest circuit and cocircuit through it among the fundamental
ones of 8 random bases, deletes every circuit maximum, contracts
every cocircuit minimum, and charges each round its number of
remaining labels. Charge per label, with the pivot quicksort of §14
for comparison (one seed each):

| family | circuit rounds, n = 128 | 512 | pivots, n = 128 | 512 |
|---|---|---|---|---|
| dyadic chain | 1.3 | 1.6 | 6.3 | 8.9 |
| random-prefix chain | 1.4 | 2.0 | 5.9 | 8.3 |
| graph, tightened | 1.3 | 1.5 | 2.7 | 3.5 |
| weight 3 band 32, tightened | 1.9 | 2.1 | 3.3 | 3.0 |
| weight 3, tightened | 2.2 | 4.4 | 4.4 | 3.7 |
| RM, hyperplane tree | 2.5 | 6.8 | 5.3 | 8.5 |
| random binary, tightened | 3.8 | 13.0 | 4.7 | 3.1 |
| random binary, random order | 4.3 | 13.6 | 5.1 | 4.2 |
| RM, random order | 3.0 | 12.6 | 3.0 | 2.6 |

The two tools are complementary. Circuit rounds are cheap on the
interleaved families with local structure, where pivots pay a
logarithm, and they grow fast on dense matroids with random orders,
where pivots are flat. The Reed–Muller hyperplane tree grows under
both. At n = 2048 circuit rounds alone cost 2.1 (dyadic chain),
5.0 (random-prefix chain), 1.7 (graph), 2.4 (banded), 9.5
(weight 3), 25.5 (hyperplane tree) and about 47 on the three dense
random-order families. So "nearly flat" holds for the graph, the
banded family and the dyadic chain only; the random-prefix chain
goes 1.4, 2.0, 5.0. The charge assumes set maxima at one comparison per label;
the true constant is larger, and the shortest-circuit search is a
heuristic over 8 bases, so absolute values mean little.

**Hybrid** (`HYBRID=1 explore_cell_peel.py`). In each cell first run
one circuit round; if it settles a quarter of the cell, repeat,
otherwise split by a pivot. Total charge per label:

| family | n = 128 | 512 | 2048 |
|---|---|---|---|
| random binary, random order | 3.9 | 4.2 | 8.4 |
| random binary, tightened | 2.9 | 2.8 | 6.1 |
| weight 3, tightened | 2.1 | 3.0 | 4.3 |
| weight 3 band 32, tightened | 1.7 | 2.3 | 2.3 |
| graph, tightened | 1.3 | 1.5 | 1.7 |
| RM, random order | 2.8 | 3.8 | 6.0 |
| RM, hyperplane tree | 3.2 | 5.2 | 8.5 |
| dyadic chain | 1.3 | 1.6 | 2.0 |
| random-prefix chain | 1.4 | 2.2 | 4.4 |

The 2048 column spoils the picture I had from two sizes. On the
dense families with random orders the hybrid costs about twice the
pure pivot method (8.4 against 3.7 for random binary), because it
pays for a failed circuit round in every cell before splitting; that
is waste of this particular rule and not growth of its own. But the
hyperplane tree (3.2, 5.2, 8.5) and the random-prefix chain
(1.4, 2.2, 4.4) grow steadily, and even the dyadic chain creeps
(1.3, 1.6, 2.0). So the hybrid is not flat on the interleaved
families either. One seed, and a heuristic choice of circuits.

**A search for orders that defeat the hybrid** (`explore_hard_orders.py`).
Hill-climb over orders of RM(3, 7), n = 128, moving one label at a
time and keeping the move if the hybrid's charge per label, averaged
over three fixed algorithm seeds, does not fall. From a
hyperplane-tree order at 2.58 it reached 3.21 after 1,600 moves and
then stalled; on five fresh algorithm seeds the final order costs
2.93, so part of the gain was fitted to the seeds. A uniformly random
order costs 3.12 on the same three seeds. So the search found
nothing worse than a random order. The final order has 26
alternations between winners and losers along its 128 labels, far
from interleaved. One matroid, one size, single-label moves: weak
evidence, and it says nothing about growth with n, which is where
the hyperplane tree is bad.

## 16. The third tool, made concrete on the two families that defeat the hybrid

Both families on which the hybrid of §15 grows are solved in O(n)
comparisons by predicting the *whole order* from dense flats and
then checking the prediction with n − 1 comparisons of neighbours.
Neither argument is implemented; confidence is high for the chain
and medium for the tree (the sampling step is argued, not run).

*Why checking is cheap.* If a predicted order g_1, (losers of block
1), g_2, … is tight along a chain of flats, then comparing each block
minimum with the next and each loser with its block minimum certifies
everything: a loser is above g_i, which is above the rest of its
circuit, and a winner is below everything outside the previous flat.
That is n − 1 comparisons for all levels at once, where a pivot pays
n per level.

*Chains.* Start from the empty flat and repeatedly add the label
whose closure gains most. On the dyadic and random-prefix chains
this recovers the canonical chain of flats (g_1 and y_1 are parallel,
then g_2 closes y_2, and so on) without any comparison.

*Hyperplane tree on RM(r, m).* The first half of the order is the
point set of a hyperplane. Sort a random sample of about 4m labels;
its cheapest quarter lies in that hyperplane with high probability
and spans it affinely, so the hyperplane is known after
O(m log m) comparisons. Recurse inside it and inside its complement.
A node with s points costs O(log² s) and there are n/s of them, so
the total is O(n), and the result is a predicted order to check.

*What is common.* In both cases a dense flat that is a prefix of the
order is determined by very few labels plus free computation. The
tool is: sort a small sample, compute the dense flats that its
cheapest labels generate, predict that they are prefixes, recurse,
and check once at the end. It fails where dense flats are abundant
and unconstrained (Kruskal orders of a grid), which is where circuit
rounds work, and where there are no dense prefix flats at all
(random orders), which is where pivots work. A proof of linearity
along these lines would need this trichotomy as a theorem with
robust versions of all three tools, including what to do when a
prediction is only partly right. I cannot state the theorem
precisely, let alone prove it; finding a dense flat through given
labels is itself a search I only know how to do by exhaustion.

**The tree argument, run** (`explore_tree_guess.py`). The prediction
was exactly the true order at every size tried, and its cost levels
off:

| n | 128 | 512 | 2048 | 8192 | 32768 |
|---|---|---|---|---|---|
| comparisons per label, prediction | 18.7 | 28.8 | 35.1 | 36.0 | 33.9 |
| with the n − 1 checking comparisons | 19.7 | 29.8 | 36.1 | 37.0 | 34.9 |

The constant is large because samples of 4d + 8 points are wasteful
at small nodes and nodes of at most 16 points are simply sorted; I
did not tune it. So the hyperplane-tree family, on which the hybrid
of §15 goes 3.2, 5.2, 8.5 and pure circuit rounds reach 25 per label
at n = 2048, is linear by an explicit method, as the count in §11
said it must be. Confidence in that statement is now high. The
method is specific to this family: it uses the affine geometry of
the points, not the matroid.

## 17. Generic dense matroids cannot be interleaved (heuristic)

A back-of-envelope estimate, not a proof and not measured. Take a
random binary matroid with n = 2R. A flat of rank R − j is the
complement of the support of a j-dimensional subcode of the row
space, so the largest such flat has n − d_j labels, where d_j is the
j-th generalised Hamming weight. A first-moment count gives
d_1 ≈ 0.22R, d_2 ≈ 0.34R, d_3 ≈ 0.48R, and d_j ≈ R(1 − c/j) for
larger j. So along *any* chain of flats, the flat of rank R − j has
at most about R + cR/j labels, hence at most cR/j + j losers. All
but O(√R) of the losers therefore sit in the last √R blocks, with
about R/j² of them in the j-th block from the end. That profile is
friendly to pivots: a loser in the j-th block from the end needs
about log j levels of splitting, and Σ (R/j²) log j = O(R).

If this is right, worst-case orders on a generic dense matroid are
not interleaved at all, whatever the adversary does, and the
measured flatness of pivots on "random binary, tightened" is not an
artefact of how I generated the orders. Interleaving needs flats of
every rank with about twice as many labels as their rank, and those
exist only in matroids with rich substructure (Reed–Muller, chains,
graphs). This narrows where a hard family can live: structured dense
matroids with many dense flats, which is also where dense flats have
so far been rigid enough to predict (§16).

**A partial check** (`explore_dense_chain.py`). Build a chain of
flats greedily from the bottom, always adding the label whose closure
gains most, and record how many of the losers the flat already holds
at a given rank. Fraction of losers inside the flat:

| matroid, n = 512 | rank R/4 | R/2 | 3R/4 | R − 8 | R − 2 |
|---|---|---|---|---|---|
| random binary | 0.00 | 0.00 | 0.00 | 0.04 | 0.34 |
| Reed–Muller | 0.00 | 0.00 | 0.00 | 0.03 | 0.35 |
| graph | 0.03 | 0.47 | 0.83 | 1.00 | 1.00 |
| dyadic and random-prefix chain | 0.25 | 0.50 | 0.75 | 0.97 | 0.99 |

For random binary matroids this agrees with the estimate: no dense
flat below the last few ranks (n = 128 gives the same picture). It
is only a lower bound on what an adversary can do, because greedy is
not the best chain; the Reed–Muller row shows how weak it is, since
the hyperplane tree is a perfectly interleaved chain there and
greedy finds nothing. So the check supports §17 for generic
matroids and also confirms that finding dense flats needs more than
greedy growth.

**Item 4 once more: local subproblems count as Borůvka.** Losers of
a restriction M|S are losers of M, and winners of a contraction M/S
are winners of M. So a public family of subsets S_i of total size
O(n) whose restrictions together have Ω(n − R) losers settles a
constant fraction at the cost of solving the M|S_i, which is linear
by induction when the S_i are small. Vertex stars of a graph are the
case of rank-one contractions. A Tanner-type matroid (labels are
the edges of a d-regular graph, each vertex imposing a local code of
rate 3/4 on its d edges, so R = n/2) has cocircuits of size about d,
which looks like large cogirth when d grows, but each vertex's local
matroid on its d edges certifies d/4 winners, n/4 in total, at cost
2n plus the local solves. So "no local structure" in item 4 has to
mean: no bounded-overlap family of small sets whose restrictions or
contractions carry a constant fraction of the losers or winners. In
RM((m−1)/2, m) the smallest sets with a constant fraction of losers
are affine subspaces of codimension about √m, of size
n / 2^(Θ(√log n)), and splitting along a hyperplane H into M|H,
M/H and the residual gives three problems of size n/2, worse than
a pivot. This is the regime Codex's projection bounds (ROW_SKETCH,
UNION_CHARGE) address.


## 18. Equal block sizes make the blocks public

A sharper form of the rigidity remark in section 14, with a short proof.

**Lemma (weights from block sizes).** Take a maximal flag of flats
F_0 ⊂ F_1 ⊂ … ⊂ F_R with blocks B_j = F_j − F_{j−1}, and give each label
x the weight w(x) = 1/|B_j| for its block. Then w(S) ≤ rank(S) for every
set S, with equality on every F_j.

*Proof.* If S meets B_j then S ∩ F_j is not inside the flat F_{j−1}, so
rank(S ∩ F_j) > rank(S ∩ F_{j−1}). Hence rank(S) is at least the number of
blocks S meets, and w(S) is at most that number. ∎

So g(S) = rank(S) − w(S) is submodular, non-negative, and zero on the flag.
Its zero sets are closed under union and intersection, the flag is a
maximal chain among them (a zero set strictly between F_{j−1} and F_j would
have non-integer weight), and all maximal chains of a ring of sets have the
same steps. Therefore:

**Corollary 1.** The block partition of a tight order is a function of the
block-size labelling b(x) = |block of x| alone. Two tight orders of the
same matroid whose labels have the same block sizes have the same blocks
(possibly in a different sequence).

**Corollary 2.** If all blocks have the same size λ (so n = λR), the blocks
are public: they are the classes of the lattice of sets with |S| = λ rank(S),
and no set is denser than λ. In particular a matroid that admits one
perfectly interleaved order has a single pairing shared by all of them,
whatever the optimum. Under the promise that the order is tight with equal
blocks, n − R comparisons find the optimum.

This removes the fixed-G hypothesis from the rigidity remark and settles the
"tension" of section 14 in the exactly uniform case: perfectly interleaved
orders carry no hidden pairing at all. A hard tight order must therefore
mix block sizes, and its hidden block structure is exactly the labelling b.
The count is again at most 4^n (it is equivalent to the win counts of
section 12), so this is a description, not a lower bound.

A companion fact for mixed sizes: on any tight order, the two most
expensive labels of a circuit lie in one block, and so do the two cheapest
labels of a cocircuit (a circuit cannot meet its top block in one label
because the block below is a flat; dually for hyperplanes).

**Check.** [explore_pairings.py](explore_pairings.py): 3,000 random binary
matroids on 8 labels and 300 on 10 labels that admit a perfectly
interleaved order all have exactly one pairing and no set denser than 2;
mode `sizes` enumerates 633,403 maximal flags of 200 random binary matroids
on 9 labels and finds the partition determined by b in every case.

What this suggests for an algorithm: the labelling b is what a solver has
to learn, and singletons (b = 1, winners with no loser attached) are what
breaks the lattice. I have no bound on how many labellings b a matroid
admits beyond 4^n, and no use of the lemma on orders that are not tight.


## 19. Projected cubic graphs: no small cuts, still easy

A candidate built to defeat the Borůvka-type tools while keeping many
interleaved orders. Take the cycle matroid of a random cubic graph on V
vertices and pass to the quotient by K ≈ 3 log₂ V random even vectors of
GF(2)^V. Circuits of the quotient are edge sets whose boundary lies in the
random subspace A, so graph cycles survive and all new circuits are long.
Cocircuits are cuts δ(X) with X orthogonal to A, so vertex stars are gone.
For small ranks the flats are those of the graph, so a greedy construction
finds tight orders with many pair blocks.

[explore_projected_graph.py](explore_projected_graph.py), comparisons per
label, one seed, answers asserted against greedy:

| n | smallest cocircuit seen | order | pivot quicksort | hybrid | circuit rounds |
|---|---|---|---|---|---|
| 120 | 14 | random | 1.6 | 2.8 | 3.1 |
| 120 | 14 | interleaved | 5.2 | 2.9 | 2.6 |
| 510 | 16 | random | 2.7 | 2.5 | 4.2 |
| 510 | 16 | interleaved | 7.1 | 2.9 | 3.5 |
| 2040 | 24 | random | 3.3 | 4.2 | 4.8 |
| 2040 | 24 | interleaved | 7.5 | 4.0 | 4.2 |

The interleaved order at n = 2040 has 733 single blocks, 587 pairs and one
final block of 85. All three generic costs grow slowly with n; on plain
graphs circuit rounds cost 1.7 at this size.

**Why the family is nevertheless linear.** The projected matroid Q is a
quotient of the graphic matroid L with rank gap K, so G(Q) ⊆ G(L) on every
order (Codex's QUOTIENTS.md, section 1). Compute the minimum spanning
forest G(L) in expected linear comparisons, discard everything else, and
solve Q restricted to G(L): V − 1 labels of corank K. Dually that is a
rank-K problem. One sampling step settles it: sort a sample of m / log m
labels (O(m) comparisons), filter the rest against the sample's basis by
set maxima (expected O(m)), and sort the survivors, of which there are
K log m in expectation. With K = O(log n) the total is O(n).

So this adds a fourth tool and a sixth item to the checklist of section 14:

6. **No easy neighbour.** The matroid must not be a quotient or a lift of
   an easy matroid with small rank gap k. The one-step argument above
   with sorting needs k ≤ n / log² n; a better general method raises the
   threshold accordingly. (An earlier version of this item said n / log n,
   which the argument given does not support.)

The algorithm may search for such a neighbour at no comparison cost. Every
matroid is a quotient of the free matroid with gap n − R, so the condition
only bites for gaps of order n. Whether a gap of εn can be paid for is the
same question as before: it needs the residual problem on the live labels
to be cheaper than a general problem of that size.


**Random interleaved orders of the standard families.**
[explore_random_tight.py](explore_random_tight.py) draws two tight orders
per matroid with the same greedy sampler and compares their block-size
labellings b (the hidden data by section 18). At n = 512, one matroid per
family:

| matroid | single / pair / larger blocks | b differs between draws | pivot quicksort | circuit rounds |
|---|---|---|---|---|
| random binary | 239 / 13 / 4 (largest 141) | 0.74 | 4.7, 2.3 | 13.5 |
| weight 3 | 220 / 30 / 5 (largest 136) | 0.76 | 3.3, 3.1 | 4.0 |
| weight 3, band 32 | 96 / 144 / 16 | 0.63 | 6.9, 5.9 | 2.1 |
| graph | 55 / 172 / 25 | 0.41 | 6.5, 5.8 | 1.4 |
| Reed–Muller | 234 / 18 / 4 (largest 148) | 0.69 | 3.2, 3.2 | 12.4 |
| dyadic chain | 0 / 256 / 0 | 0.00 | 9.5, 9.3 | 1.9 |
| random-prefix chain | 0 / 256 / 0 | 0.00 | 9.3, 8.7 | 2.0 |

Three groups, none hard. Dense matroids admit almost no pairs under this
sampler, so their tight orders are a long free prefix and one large block,
which pivots handle. Chains always give the same public pairing, as
Corollary 2 of section 18 predicts. Sparse matroids give many pairs and an
unpredictable b, but there circuit rounds are cheap. The projected graphs
above are the only family so far with many pairs, unpredictable b and
slowly growing round costs together, and they fall to the quotient tool.
The sampler is greedy, so "dense matroids admit almost no pairs" is a
statement about this sampler, not a proof.


## 20. The tools as predictors

Codex's SQUARE_REPAIR.md proves that it is enough to *predict*: if every
minor has an expected linear-comparison procedure whose guess has fewer
than 3 − 2√2 ≈ 8.6% wrong membership bits in expectation, exact
optimisation is expected linear. That is the right common form for the
tools of this file. Each is a predictor, and the trichotomy conjecture of
the summary becomes: on every matroid and order, one of them reaches 8.6%.

The simplest predictor is quantile buckets: place each label in one of K
buckets (n log₂ K comparisons), then inside each bucket contract what lies
below and guess that a label wins when it wins under most random internal
orders. [explore_bucket_predict.py](explore_bucket_predict.py), wrong
fraction at n = 512:

| matroid, order | K = 4 | K = 16 | K = 64 | predictor that does work |
|---|---|---|---|---|
| random binary, random | 0.004 | 0.004 | 0.004 | buckets |
| random binary, tightened | 0.018 | 0.012 | 0.014 | buckets |
| Reed–Muller, random | 0.008 | 0.025 | 0.010 | buckets |
| random binary, sampled interleaved | 0.031 | 0.029 | 0.037 | buckets |
| Reed–Muller, sampled interleaved | 0.045 | 0.123 | 0.051 | buckets (marginal) |
| weight 3, tightened | 0.113 | 0.107 | 0.064 | buckets at K = 64, circuit rounds |
| weight 3 band, tightened | 0.256 | 0.207 | 0.162 | circuit rounds |
| graph, tightened | 0.279 | 0.316 | 0.242 | circuit rounds |
| graph, sampled interleaved | 0.475 | 0.457 | 0.379 | circuit rounds |
| Reed–Muller, hyperplane tree | 0.498 | 0.486 | 0.369 | predicted order (section 16) |
| dyadic and random-prefix chains | 0.50 | 0.50 | 0.50 | public pairs (section 18) |
| projected cubic graph, random | 0.127 | 0.041 | 0.008 | buckets |
| projected cubic graph, interleaved | 0.390 | 0.324 | 0.285 | graphic neighbour (section 19) |

Buckets reach the threshold exactly on the orders that pivots already
handled, and are near coin-flipping on tight orders with small blocks.
Every row has some predictor that works, but four different ones are
needed, and I have no argument that these four cover every case. One seed
per row.

The relaxation to 8.6% is real slack that none of my tools uses yet: a
predictor may be wrong on a constant fraction of labels. For example the
block lemma of section 18 needs all blocks equal; a version tolerating a
small fraction of odd blocks would be a predictor in this sense. I do not
have one: a single early label outside the pattern can change the top of
many fundamental circuits.


## 21. The block lemma is not robust

Section 20 asked for a version of the block lemma that tolerates a few
odd blocks. There is none of the obvious kind.

**Example (fan).** Take the fan graph: a hub joined by spokes s_1, …, s_k
to a path with rim edges r_1, …, r_{k−1} (r_j joins the ends of s_j and
s_{j+1}). Here n = 2k − 1 and the rank is k, so a tight order with blocks of
size at most two has exactly one single. Start with the single s_i and
grow the covered interval of spokes one step at a time to either side:
each step adds a pair, {r_j, s_{j+1}} to the right of i and {r_{j−1}, s_{j−1}}
written as {r_j, s_j} to the left. So the rim edge r_j is paired with
s_{j+1} when j ≥ i and with s_j when j < i. Moving the single from one end
to the other changes every pair, and one hidden label of weight log₂ k
bits decides the whole pairing.

**Check.** [explore_block_robust.py](explore_block_robust.py) enumerates all
maximal flags with blocks of size at most two in random binary matroids
and compares pairings whose single sets differ in one label (distance 2):
all 4 pairs can differ at n = 9 (261 matroids with a choice), 4 of 5 at
n = 11, all 5 at n = 12.

What does survive is a one-sided statement, with a two-line proof. If two
such orders have single sets U and U′, then every flag set F_j of the first
order splits at most |U − U′| pairs of the second:
rank(F_j) = w_U(F_j), and rank(F_j) is at least the number of blocks of the
second order that F_j meets, which is w_{U′}(F_j) plus half the number of
split pairs. So the second pairing is nearly contiguous in the first order
(the fan shows it can still be shifted everywhere). The fan is a graph and
is easy for other reasons; the point is only that guessing the singles
approximately does not give the pairs approximately.


## 22. An independent check of the repair step

Everything now rests on Codex's reduction from prediction to exact
optimisation (SQUARE_REPAIR.md, then SHARED_PADDING.md and
THINNED_SQUARE.md), so I re-implemented one level of the four-corner
repair from the text alone, without reading Codex's own check:
[check_square_independent.py](check_square_independent.py). The corners
are computed by plain greedy, the two filters are applied as described,
and every label a filter fixes is asserted to have that status in the
corner it is fixed for. Predictions are the true optimum with each bit
flipped independently.

No assertion fails on any of the nine standard instances (20 trials each
at n = 128, 8 at n = 256). Live labels handed to the four children, as a
fraction of n, at sample rate 2/7:

| error rate | measured, range over instances | bound for fresh predictions |
|---|---|---|
| 8% | 0.81 to 0.90 (n = 128), 0.81 to 0.86 (n = 256) | 0.97 |
| 15% | 0.98 to 1.07 over 20 trials (1.06 to 1.19 on a 5-trial rerun whose predictions happened to have 18% errors) | 1.32 |

So the plain square contracts at 8% and not at 15%, as the note says: the
range between 8.6% and 5/32 needs the thinned variant, which I have not
checked. The noise here is independent bit flips, the friendliest case;
the note's bound is for arbitrary predictions.


**Thinned repair as well.** [check_thinned_independent.py](check_thinned_independent.py)
does the same for one round of THINNED_SQUARE.md, again from the text
alone: sample at rate 1/3, solve F₀, keep its surprises and a third of the
rest, solve F₁ and F₂, apply the final filters. Seven matroids at n = 64
with three kinds of prediction each (random flips, the cheapest rank-many
labels, flips plus a dependent block of labels), 600 rounds per case, and
the same at n = 96 with 60 rounds. On every round: all fixings agree with
greedy, the certified mistakes are real mistakes of the prediction and
survive the final filters, and z ≤ h. The expectations agree within
sampling noise: requested size P against (4n + 24 E i)/9 within 0.01 n in
both directions (the derivation makes it an equality), survivors V against
9 E z − 6 E i within 1 label, and 9 E P + 4 E m ≤ 4n + 32 E h up to that
noise. Predictions with half the bits wrong (cheapest rank-many labels on
the chains) are included and behave as the formulas say. I have not
checked the recursion over many rounds, the padding construction of
SHARED_PADDING.md, or the Lean files.


**The padding construction.** [check_padding_independent.py](check_padding_independent.py)
builds the free product of SHARED_PADDING.md from its rank rule for a
random binary M and checks the stated properties on four instances
(n, t) = (5, 2), (4, 3), (7, 1), (2, 6), with 3,000 samples per property:
the rank function passes sampled submodularity and unit-increase tests;
greedy in the stated order returns C, the optimum of M and the complement
of that optimum in each dual copy; every prefix has 0 ≤ 2r(P) − |P| ≤ 5n
(largest seen 21 of 25, 16 of 20, 30 of 35, 9 of 10); the connectivity
bound min(4n, |X|, N − |X|) holds on about 9,000 sampled cuts per
instance and is attained; the dual rank equals the rank of the mirrored
set; every sampled half meeting the counting condition is a basis, and
uniform random halves are bases in 3000, 2998, 3000 and 2899 of 3000
draws. Nothing failed. Connectivity and the axioms are sampled, not
exhausted, and the transfer of prediction rates is not tested.


**The whole recursion.** [check_thinned_recursive.py](check_thinned_recursive.py)
runs thinned repair end to end with a noisy oracle as predictor: each
requested solve gets the true optimum of its minor with every bit flipped
with probability δ, repeats rounds on the residual with that prediction,
and solves its three requests per round recursively (greedy below 12
labels). The answer equals greedy on every run. Total volume (sum of
ground sizes over all solves, the quantity the scans pay for) per label:

| n | δ = 0.10 | δ = 0.15 |
|---|---|---|
| 64 | 1.6 to 2.5 | |
| 128 | 2.2 to 3.0 | 2.2 to 3.8 |
| 256 | 2.0 to 2.8 | 2.4 to 3.3 |
| 512 | 2.3 to 3.5 | |

Ranges are over the seven to nine standard instances, one seed. The
volume stays a small multiple of n with at most a slow drift, well under
what the proof's constants allow (about 9n at δ = 0.10). The predictor is
an oracle with independent errors, so this confirms the repair, not the
existence of a predictor.


## 23. Tight orders as (basis, order of the basis), and what the exchange graph misses

Two remarks after reading Codex's SWAP_COMPONENTS.md.

**Tight orders are exactly "losers as low as possible".** Take any basis G
and any linear order σ of G. For a label l outside G let top(l) be the
σ-largest element of its fundamental circuit C(G, l) − l, and place l
immediately after top(l). The result is a tight order with optimum G and
blocks {w} ∪ top⁻¹(w), because l lies in the closure of the first j
winners exactly when top(l) is among them. Every tight order arises this
way. Every order π has the same optimum as its tightening (keep the order
of the winners, move each loser down to just above top(l)), so a lower
bound may restrict itself to tight orders, and the hidden data of any
input is (G, σ, top). The number of blocks with a loser is at most the
size of the largest square submatrix of the fundamental matrix of G that
can be permuted to triangular form with non-zero diagonal; for a random
dense matrix that is O(log n), which is why dense generic matroids admit
few pairs (section 19).

**The public pairing is invisible to the possible-exchange graph.** On a
chain matroid with no comparisons made, any two labels of a component are
joined in Codex's graph (contract the rest of a circuit through them), so
the bounded-degree preparation conjecture sees a clique. Yet by section 18
the guess "the cheaper label of each public pair wins" is exactly right on
every perfectly interleaved order, at n/2 comparisons, and the repair
machinery of section 22 turns a guess into an exact answer at a cost
governed by its error. So prediction under a promise (here: the order is
tight with equal blocks) is a preparation step that the exchange graph
does not measure. I have no bound for that guess on other orders of the
same matroid.
