# Independent audit of the polyloglog bound

Date: 25 December 2026. Snapshot: cb716e4 as merged into `wild-labels`.
Three referees (Claude subagents, each with a fresh context and an
adversarial brief) read disjoint layers of the proof of

    O(n (log₂(2L))^13) expected comparisons,     L = 1 + log₂ n.

Each was asked to find errors, not to confirm. Each re-derived the
steps in scope by hand and ran its own brute-force checks. None used
the repository's `check_*.py` or the Lean files.

**Outcome.** No error found in any layer. The referees put their
confidence at about 90% for the composition, 85 to 90% for the local
theorem and about 90% for the foundations. These are not independent
of each other's assumptions, so the chain as a whole is less certain
than any one layer. The gaps below are omissions of facts that the
referees could supply, not holes they could not fill.

## What was covered

| Layer | Files | Verdict |
|---|---|---|
| Composition | STOPPED_PATHS, CHANNEL_SPLIT §6, BATCH_VARIANCE §5, SQUARE_REPAIR, one-fixing | no error |
| Local theorem | CHANNEL_SPLIT §§1–5 | no error |
| Foundations | SCORE_WINDOWS, MASK_SWITCH (2), LOCAL_CUT local construction, HEAT_WINDOWS §2 and §4, GROWING_BALLS | no error |

## Gaps worth closing in the text

Composition.

1. STOPPED_PATHS path lemma. H(T) has to be read as the entropy given
   the sorted anchors and the entire client tape. The proof and the
   later use need this reading. State it.
2. STOPPED_PATHS error accounting. The factor two comes from the
   recursion Err(v) ≤ 2e_v + Err(c₁) + Err(c₂), with Err measured
   against the exact optimum of the node's actual minor after any
   wrong ancestor fixings. The text never writes this recursion.
3. Path lemma. Termination (every paid test is a new comparison) and
   the sum-of-conditional-probabilities step behind 32n are omitted.
4. BATCH_VARIANCE §5 minimax. The loss normaliser is written for the
   √L induction. For this result it must be comparisons/(K n b^13)
   with a constant K uniform in the prior.
5. Interface. The composition needs the local theorem for a prefix of
   arbitrary random size on an arbitrary minor, with hypothesis
   checked on the history-conditional prior and with O(Bu) as an
   expectation. The statement is consistent with this but does not
   say it.

Local theorem.

6. CHANNEL_SPLIT §5. p_G(t) is given no sigma-field, and the score
   window lemma is quoted for scores independent of the order. The
   argument holds because the score-window bound is pointwise in the
   order and the signs are an analysis device. Define
   p_G(t) = E[1_G | Y_s, Y_t] and say so. The dependence of the
   observation on the true order is exactly what the slack term
   √(V g) pays for.
7. CHANNEL_SPLIT §4. The active/inactive separation needs two facts:
   a good inactive label is unselected, and |qᵢ − qⱼ| ≤ d_ij.
8. CHANNEL_SPLIT §3. H ≥ Ω(θ/B⁴) is asserted. It follows from
   h ≥ c₀θ/4, which in fact gives θ/B³.
9. CHANNEL_SPLIT §5. The bad set depends on v and is measurable at
   t+v, and the mass bound is deterministic given that history. This
   is what makes the product bound legitimate.
10. Statement. The predictor uses two observations and private coins,
    u is random, and predicted labels may include loops. C₀ and hence
    all constants depend on δ through ε.

Foundations.

11. SCORE_WINDOWS lines 116–120. The paragraph on conditioning the
    residual comparison tree states no inequality and "potential" is
    undefined in that file. Everything up to (4) is proved.
12. MASK_SWITCH (2). The proof is a pointer. It reconstructs through
    SHARP_MASK §3 and SLACK_GRAPH, constants included, but should be
    written out, with the calibrated synthetic law named.
13. LOCAL_CUT. The "3K errors for both unpadded primal pools" used by
    SCORE_WINDOWS is a corollary that is never stated. It needs only
    a cut that is locally maximal under single-fragment flips.
14. GROWING_BALLS restart. Needs s_new(X) ≥ 0 and P′ ≥ P − B + J
    pointwise, and that only the ratio is guaranteed to grow.
15. HEAT_WINDOWS §2 says independent smoothing. Later uses smooth
    with correlated low-rank noise. The Laplacian property survives
    any mixture of translates.

## Brute-force checks the referees ran

* One-fixing on 2,496 (matroid, order) pairs, random binary and
  graphic, n = 4 to 6, every fixed set and prediction pattern. Also
  an independent run over binary and uniform matroids up to n = 7.
  Worst ratio exactly one.
* Path lemma simulator on 30 random skewed priors with an adaptive
  client and exact posteriors. All probability and information bounds
  held.
* Shared-sample square at rate 1/4, exact enumeration on 300 random
  matroids. Size bound held, tight at zero errors.
* I-MMSE identities for a random prior on three bits, agreement to
  six digits.
* Hellinger step, row TV and convexity remainder, covariance against
  disagreement, each on 2·10⁵ or more random laws. The remainder
  constant c₁ = 1 is tight.
* Lattice submodularity and Laplacian Hessian of the smoothed
  maximum-basis function on random binary matroids.
* Integral identity, λ identity, promotion costs, 3k pool bound and
  K ≤ 2 E λ(U) on random small matroids.

## Not audited

RANDOM_EPOCH and SUBSORT (no longer on the main line), BATCH_VARIANCE
§§1–4, the cited set-maxima bound, the Lean files, uniformity of
constants for small n, and stochastic-calculus rigour beyond the
standard level for bounded coefficients on a finite state space.

## Fourth audit: the cubic bound (d17492c)

A further independent reader went through CHANNEL_ASSIGNMENT,
CHANNEL_TIME and the parts of CHANNEL_BANDS still used by the
O(n b³) argument, taking CHANNEL_SPLIT §5, HEAT_WINDOWS and
STOPPED_PATHS as given. No error found. Stated confidence about 85%
that the local theorem with g ≤ cT/B³ and the global O(n b³) count
are correct as written. The later quadratic version (122a09d) has
not been audited.

Gaps that need words.

1. CHANNEL_TIME lines 48–51. The interval chosen by integration no
   longer has hW ≥ Ω(T/B) as in CHANNEL_BANDS line 28, only
   h ≥ Ω(θ) and W ≥ Ω(T/B). Nothing later uses hW, but say so.
   CHANNEL_BANDS line 176 is superseded.
2. CHANNEL_ASSIGNMENT has no explicit local statement. It has to be
   inferred from lines 161–164.
3. Order of constants. μ = c₄/k needs c₄ ≤ βκ/√2 and κ depends on ε
   through the padding. State the order ε, κ, β, c₄, c₀, c.
4. Lines 62–64. The numeric requirements are λ ≤ 1/21 for the 7λqᵢ
   bound and 7λ < 1/4 for at most K positive entries. Regularity is
   strict.
5. Line 104. "hence |qᵢ−qⱼ| ≤ dᵢⱼ" always holds. The step that
   matters excludes the a/2 branch of the minimum, by βλ < 1/(2√2).
6. Line 118. The cross term is 2(pᵢ−pⱼ)(p_l−p_*) and needs
   X_il > 0 to use (1).
7. Line 145. "TV < 1 by the two drift bounds" is the TV drift rule
   alone, three times 1/4.
8. Line 78. With V(h) ≤ 4W from CHANNEL_TIME the bound on E∑q is
   8W, not 4W. Constants only.

Checks run. 1,800 random laws on three to six bits with
K from 2 to 1000 and λ from 0.01 to 0.3, the objective J minimised
exactly through its symmetric dual. The disagreement identity, the
price bound αᵢ ≤ 3λqᵢ, inequality (1), the support bound, the
supermartingale step, the convexity remainder in both forms and
inequality (2) on 18,577 columns all held to rounding. TV between
rows never exceeded the explicit two-case bound.

Not checked in this pass. The second drift estimate and the
separation step of CHANNEL_BANDS, both superseded by the assignment
rows. The continuous Gaussian channel was not simulated. The time
tests used discrete observations. Measurability of the tie-broken
minimiser in degenerate cases.

## Fifth audit: the O(n log log n) bound (9546784)

An independent reader went through CHANNEL_SPECTRAL §§1–2 and
CHANNEL_RAMPS §§1–5, taking the earlier audited links as given.
No error found. Stated confidence about 88% that the local theorem
(g ≤ cT/B gives u labels with E u ≥ Ω(T/B), at most δ E u/2 errors
and O(u log 2z) comparisons) is correct as written. The remaining
doubt was placed in the inherited Hessian mass bounds and score
windows, not in the new steps.

Gaps that need words.

1. CHANNEL_RAMPS line 33 cites CHANNEL_SPECTRAL §1 for the ramp
   inequality, which is in its §2. Display (1) is a rerun of §1
   with new clipping limits, not a quotation.
2. CHANNEL_SPECTRAL lines 63–64. Say that tr f(C) ≤ 0 with
   |tr f(C)| ≤ ln(H/l) tr C, so only the end term on [h, h+v]
   survives, bounded through V(h) ≤ 4W.
3. CHANNEL_RAMPS lines 105–107. Distance order must be by the
   least distance from the centre to the d-ball. The cap counts
   centres within 1/4 + d ≤ 1/2.
4. Line 73. The bound on θ⁵z⁵ depends only on c₁ and C₁, not on η
   or d₀. This is what makes the order d₀, η, c₀ non-circular.
5. Section 4. The contradiction uses the first two markings on
   (i,j) only and the third on both (i,j) and (l,j), including l
   not active at j.
6. Line 61. For z = 1 minimality needs e_ij ≤ 4^j separately.
7. The letters c and b are each used for two things.

Checks run. Ramp identities and all four parts of display (2) on
200,000 scalar cases and 3,000 posterior pairs from the Gaussian
channel. The whole construction of sections 2 to 4 on 4,000 channel
pairs, 1.84 million label pairs, 1,310 losing, each with a marked
endpoint at the larger scale. A Monte Carlo test of the drift step.
The existing check_channel_ramps.py runs clean but does not use the
Gaussian channel, display (1), blocks, padding or the Hessian
charges, and 91% of its close pairs are exceptional, so it says
nothing about budgets. A checker should keep scales j ≥ −20. Below
that, rounding in the eigendecomposition of a singular covariance
produces spurious failures.

Not checked in this pass. Lean files, HEAT_WINDOWS, the Hessian
bounds taken from CHANNEL_BANDS and CHANNEL_SPLIT, STOPPED_PATHS
budgets, CHANNEL_BALLS, CHANNEL_SPECTRAL §§3–6, and display (1) end
to end with asymptotic constants.

## Sixth audit: retention and range (5386b69)

An independent reader went through CHANNEL_RETENTION and
CHANNEL_RANGE, taking CHANNEL_RAMPS, SCORE_WINDOWS, LOCAL_CUT and
STOPPED_PATHS as given. No error found. Stated confidence: about
88% for the local strengthening E u ≥ Ω(T z³), about 82% for the
cost O(n log₂(2b) + D), about 80% for the local result of
CHANNEL_RANGE. CHANNEL_MARGINAL (d7ca386) has not been audited.

Gaps that need words.

1. CHANNEL_RETENTION lines 49–56. With the stated constants
   C₀ is at least about 3.3·10¹¹, so R = 1 unless h is above
   about 6900. The h³ gain hides a factor 1/C₀.
2. Lines 58–70. "Hold unchanged" hides that c₁ shrinks, since the
   energy is 3W/64 and not W/16, and that C₁ is chosen after it.
3. Lines 101–110. CHANNEL_RAMPS and CHANNEL_BANDS cite HEAT_WINDOWS
   §4, which uses one offset per label and sorts the ball. One
   offset per block is legitimate for three reasons that should be
   stated: a block has one width, the error bound is linear in
   labels so only the uniform marginal offset of each label
   matters, and the fragments of a block at distinct grid points
   are disjoint with minors fixed by the height, the scores and an
   unweighted cut.
4. Lines 113–121. The small solver is exact, so the error
   accounting is untouched, and adaptivity is covered by
   STOPPED_PATHS line 134. B ≤ b holds only above density 1/L.
5. CHANNEL_RANGE lines 13–16. P_j and hence Q average over the
   time t in [h, 3h/2] as well as over the noise. This is
   essential and should be explicit. See the test below.
6. Lines 39 and 99. Existence of z needs c₁ ≤ 2⁻²⁵ and the W/128
   claim needs 2¹⁸c₁/z ≤ 1/128. They are compatible exactly at
   c₁ = 2⁻²⁵, with no room.

Checks run. The occupation inequality of CHANNEL_RETENTION §1 by
quadrature for priors from 1/2 down to 10⁻¹⁶, largest ratio of the
two sides 0.157. The curvature and tangent bounds on a grid. The
supremum of ln(1+x³)/x, 1.1244. All exponents in exact rationals.

Test against the displaced pairs of DEVIATION_MASS §2, computed
for L from 2⁴ to 2¹⁶⁰. The ratio gB/T rises from 0.26 to 0.48 and
tends to 1/2. The slack is exactly V(t)/2. Blocks are singletons
and z is 1 or 2. Given A at most about 2m·a labels can be predicted
while T/(2m·a) grows like B/2, so a prediction of Ω(T) labels
would be a contradiction. There is none. The hypothesis g ≤ cT/B
fails for the small c of the proof, and the example shows that
this theorem would be false with c ≥ 1/2. For CHANNEL_RANGE the
slack bound forces h of order B, and then Q is about h/100
because the energy-weighted log variance drifts by t/2 across the
averaging window. With Q defined at a fixed time the spread would
be only about √h scales and hypothesis (1) would hold here for
large L. The reader did not work out whether that would be a real
contradiction. Either way the time average in gap 5 carries the
argument.

## Seventh audit: independent nonidentical weights (dd435bd)

An independent reader took [PRODUCT_EXACT.md](PRODUCT_EXACT.md)
with the six questions of the earlier audits. No error was found.
Confidence that the theorem holds: about 93%. Confidence that the
written proof is complete at referee standard: 75 to 80%.

Two harmless looseness points. Bound (2) is vacuous at j = 1, and
the second stage is then paid trivially by n·m₂ = O(n). The count
of excluded labels is (j−1)n/2^b, not jn/2^b.

Gaps, most important first.

1. Section 4 is a sketch. "All certifications and the resulting
   minor are determined by these data" compresses an induction over
   paths of retained states. It uses, without saying so, that the
   algorithm reads only the retained state and that the witness
   sort of i affects nothing but the candidate ID. This is the step
   that most deserves a formal lemma.
2. The order of formal slots is never spelled out: left slots after
   a boundary, then interior chain members, then right slots before
   the next boundary, with ties by ID. Sections 1 and 5 depend on
   it, and so does the nesting behind "at most one gap".
3. The bad marks term uses the unconditional O(d) bound and drops
   the conditioning on i being active. Valid, but unsaid.
4. Stack comparisons and anchors in the merge are not billed
   (negligible). The index of the order statistic is not checked to
   lie in 1..q (it does). "Eligible" means mass ≥ d and "heavy"
   means > d.
5. The paragraph on ties in Scope was read, not proved in detail.
6. Machine checks are thin. Lean has the sandwich, the counting
   identity given equal completion counts, and one inequality. The
   repository script does not touch sections 4 and 5.

Checks the reader ran. The repository script passes. An independent
implementation of the stage algorithm with small free parameters
(d between 0.21 and 0.34, M of 2 or 3, q up to 3) on 300 random
binary matroids of 8 to 14 labels with nonidentical laws: exact
answers, sound brackets and identity (1) on 1,800 runs, half of
them on orders not drawn from the laws; with all keys but one
frozen and that key swept over every rank (3,249 sweeps), the
anchor chain and the exit state were functions of the data listed
in section 4, and at most one nonpoint gap was charged per side
per entering state (0 violations in 21,943 charges). A separate
simulation of the discard-both stack found every cancelling window
of length 2h to hold at least h bad candidates, with a failure rate
per index of about 2p. The probabilities at the real parameter
sizes were checked by hand only. At the first stage M = 2^160, so
for n below 2^160 the algorithm simply sorts within 160n
comparisons. The constant is for the proof only.

## Eighth audit: hidden mixtures of product laws (448d11d)

An independent reader took sections 1 to 6 of
[ANCHOR_INFORMATION.md](ANCHOR_INFORMATION.md) and the two stated
consequences. No error was found and no counterexample to any step.
Confidence that theorem (1) holds: about 88%. Confidence that the
written proof is complete at referee standard: about 70%. The
shortfall is exposition.

Gaps, most important first.

1. "Public history" is never defined as a filtration. Three
   arguments need the same object: the Markov bound behind (2), the
   chain rule for the information about Z, and the decoder, which
   must replay it. The reader checked by hand that it is replayable.
   The text should also say that searches are prepared afresh after
   every pilot and that the frozen batch at t uses exactly the
   search of pilot t+1, since the factor s/T relies on it.
2. The threshold step of section 5 is only sketched. Two facts are
   needed. In direction L every label saved now is in the recorded
   basis, so its threshold depends only on outsiders, whose
   positions are known. In direction R no label saved now is in the
   basis, so the fundamental circuit consists of known positions.
   Both were proved by hand and confirmed by brute force.
3. The iterated integration of section 5 is right but informal. The
   precise statement is that the event of a given message lies in
   the intersection of the events that each saved key falls in an
   interval, determined by the message and the keys exposed
   earlier, of reference mass at most 2^(−m/2).
4. The Jensen step for the entropy of inserted bins needs
   u log(1+c/u) to be increasing, not only concave.
5. "Uniform active ID, skipping" has two readings. Both give the
   bounds of sections 3 and 4.
6. In section 1, "the number left undecided is exactly the sum of
   charges" is an identity for the total, not per label.
7. With m₁ = 2^20 no stage runs unless log₂ n exceeds 2^20. Below
   that the algorithm sorts. The constant is for the proof only.
8. The section on adversarially moving labels was read, not audited.

Checks the reader ran. Exact arithmetic for the constants of
section 6 (the coefficient on W is 0.0604, above 1/20). The stage
arithmetic on a grid of m, n, s. The tilt inequality on 2,000
random joint laws. The group count and light score on 3,000 random
score vectors. On 4,000 random binary matroids of up to 9 labels
with random chains, points and groupings: brackets were sound, the
undecided count equalled the sum of 5,778 charges, and for every
charge the threshold computed from the recorded basis and the known
positions forced exactly one group, the true one. Sections 4 to 6
beyond these numerics were checked by hand derivation only.

## Ninth audit: blocks and neighbourhoods (6e44f74, 0b8dc4d)

An independent reader took what is new in
[BLOCK_ANCHORS.md](BLOCK_ANCHORS.md) and
[GRAPH_ANCHORS.md](GRAPH_ANCHORS.md), with the two earlier notes
taken as given. No fatal error. One small definite error, in an
example. Confidence that the theorems hold: about 88% for blocks
and about 80% for neighbourhoods. Confidence that the texts are
complete as they stand: about 55% and about 40%.

**Error in the path example** (GRAPH_ANCHORS, "A separation even on
a path"). "Given S, the two lists of marked endpoints, one per
colour, have identical relative orders, uniform on |S|!
permutations" is false as written. The red endpoint of a matching
edge can be even, with key U_e, or odd, with key 1+U_e. Across the
two parities the red and blue orders are deterministic and
opposite. Exact enumeration on a path of 5 vertices with matching
edges (0,1), (3,4) and red endpoints 0 and 3 confirms it. Fix: keep
only the matching edges whose red endpoint has the majority parity,
which loses a factor of at most 2. The conclusion Ω_c(n log n)
stands.

Gaps, most important first.

1. Both notes import the pilot analysis of ANCHOR_INFORMATION "as
   before" while changing the public history (block sorts, edge
   bits, sorts of small groups, forgotten points). The reader saw
   no failure, but that every input to a posterior can be replayed,
   also by the decoder before the current keys are exposed, is
   asserted and not proved.
2. The decoders (BLOCK section 4, GRAPH section 5) are sketches.
   The "necessary event" needs the decoder to output the true
   bracket for every key vector under the reference draw. Nothing
   of this is formalised or tested. The scripts cover only the
   local interface.
3. GRAPH compares L slots with an R slot cutoff on one formal line
   and places a group "immediately after the point". Consistency
   with raw slots at the same anchor was checked by hand. The note
   does not state it.
4. GRAPH section 6 hides linear terms that depend on b in O_b(n):
   edge outcomes, up to n(b−1)/2 bits, and h bits per target.
5. Uniformity in b of every O(·) is never stated. It is needed if
   b is to grow with n.
6. The exception bound of BLOCK section 3 is right but not written
   out.

**Dependence on b.** Polynomial in both theorems. Tracing the
constants, blocks cost about b³ log b · n + b⁴ I(Z;Π) + b³ D, and
neighbourhoods about b⁶ n + b⁶ log b · I + b⁵ D as written. Each
factor has a local cause: one marginal test per block, the 2b+1
colours for interface conflicts, and reports for blockmates. For
b = log log n the block bound is n (log log n)³ log log log n. The
bounds beat sorting only for b below about (log n)^(1/3) and
(log n)^(1/5).

**The half-wise independent groups** of FOR_CODEX.md section 6.
Only b = w applies, so the block theorem gives O(w³ log w · n). A
constant independent of w is not reachable with the machinery as
written. A partial improvement is available: hide the whole group
but test up to w/2 targets in it, which are mutually independent,
so the iterated integration still multiplies. That would bring the
dependence to about w or w², not to O(1).

Checks the reader ran. Both repository scripts pass, and they cover
only the local interface. The two Lean files build. Constant
arithmetic for several b. Exact enumeration of the path law behind
the error. 20,000 random trials of BLOCK sections 1 and 2 on binary
matroids of up to 12 labels with blocks of up to 4: certified
decisions correct, the undecided count equal to the sum of 53,430
charges, and a unique threshold for each charged label. Messages,
decoders, probability bounds and the pilot analysis were read and
reasoned, not machine checked.

## Tenth audit: information shared by two suborders (488b09b)

An independent reader took [SUBORDER_CUT.md](SUBORDER_CUT.md), with
the interval and interface machinery of the earlier notes taken as
given. No error was found. Confidence that the theorem holds: about
88%. Confidence that the text is complete as it stands: about 70%.

The reader looked for a hidden use of conditional independence and
found none. Groups are scored by the actual posterior at the
freezing history, so each light group has true probability at most
2d there. Independence is used only under the artificial product of
the marginals of block reports, and that is paid by inequality (4)
and the potential.

Gaps, most important first.

1. The block decoder works from reports, crowd flags and block
   orders, with brackets tightened through promoted blockmates of
   unknown order. BLOCK_ANCHORS exposed numeric keys instead. The
   repository script covers only b = 1. The reader derived the step
   again and tested b = 2 by brute force with no ambiguity.
2. "Use its true conditional kernel given X also under the product"
   is undefined for report vectors outside the support of the true
   law, which the product can charge. Send those to a dummy message.
3. The potential argument of section 5 is terse. Each line checks.
   Left implicit: U and V are relative to the fixed active set of
   the stage, and decisions are functions of public data.
4. How the cut enters is sound: the cut is independent of the order
   and the tape, so given any history the active blocks still have
   fair independent colours. It should be said that a_i in (1) is
   taken at the history of the pilot with the hypothetical batch
   there.
5. "J = 0 with pair blocks" for the twin lists needs the
   interleaving of the two lists to be fixed, as with keys U_i and
   1+U_i.
6. The dependence on b is not written out. Following the constants
   gives O(b²(n+J)) plus O(n log b) for sorting blocks.

Sanity tests by exact enumeration. J = 0 for uniform orders and
point masses. J ≤ 1 on mixtures of two orders. Twin lists: J grows
with m as expected for individual colours and is 0 for pair blocks.
Three lists with σ₃ = σ₁∘σ₂: J grows for individual colours. Pairs
with parity-coupled bits: small J, and the instance is solved by
comparing pairs. No prior was found with J = O(n) where linear cost
looks implausible. Inequality (4) held on 3,000 random tables, with
equality attained. The bound J ≤ I(Z;Π) + E I(Π_A;Π_B | Z) held on
200 random mixtures. The block decoder test: all 20,160 orders of
8 labels in 4 pair blocks with 2 anchors, on 4 binary matroids,
32 runs, all assertions passed. The Lean file covers only the
algebra of (4) and one bookkeeping lemma.

## Eleventh audit: crossing matchings and improving cuts (2f4be1d)

An independent reader took [MATCHING_PILOT.md](MATCHING_PILOT.md)
and [IMPROVING_CUTS.md](IMPROVING_CUTS.md). No error was found.
Both are statements for every fixed order, with the size k of a
maximum matching of crossing improving exchanges as parameter.
Confidence that the statements hold: 95 to 98%. Confidence that the
texts are complete: 85 to 92%.

Gaps, most important first.

1. The conditional sentence of IMPROVING_CUTS, "if such menus with
   uniformly linear block solvers are available on every minor, the
   general linear bound follows", needs menus with a crossing
   matching of O(n/log n) for every order of every matroid met in
   the recursion, and linear block solvers. Both are assumed. The
   second assumption is close to the conjecture unless the blocks
   are structurally easy. About 75% that the implication holds as
   stated. PREDICT.md was not audited for it.
2. The conditioning in the pilot recursion is left to the reader.
   The pilot at a node is fixed by the tape of its subtree, which
   is independent of the mask of that node, and the input of the
   node depends only on ancestors and earlier siblings. With that,
   E pending ≤ 3 E pilot holds conditionally at each node.
3. The set maxima bill, the round arithmetic, the forced change and
   cancellation, and bound (1) were checked by hand and hold.

What the two notes give on test priors, with natural choices of
basis and blocks at n = 24. Point mass: k = 0. Uniform order on a
uniform matroid with pair blocks: k linear, so the pilot costs
n log n and the error bound is useless. Twin lists with adjacent
twins: k = m − 1, no gain, while SUBORDER_CUT with pair blocks
gives O(n). Three lists with σ₃ = σ₁∘σ₂: k linear. Doubled cycle:
k ≤ 2. No statement here gives O(n) for all priors. Solving the
blocks is never billed.

Checks the reader ran. Both repository scripts pass with the
figures of the notes. An independent script: 4,000 random cases on
uniform matroids and vector matroids over three fields with up to
11 labels, all identities and inequalities of IMPROVING_CUTS held;
the pilot recursion with real keys on six families, with
maximality, k/2 ≤ |M| ≤ k and the round recurrence holding in every
run. The Lean files were read, not rebuilt by the reader.

## Twelfth audit: the global assembly of the headline

An independent reader followed the chain from the local theorem to
the headline: [CHANNEL_RAMPS.md](CHANNEL_RAMPS.md) section 5,
[STOPPED_PATHS.md](STOPPED_PATHS.md), the minimax step and exact
repair through BATCH_VARIANCE section 5 and SQUARE_REPAIR. No error
was found. Every link has its hypotheses met by the one before. But
three interfaces are stated in the text for an older version of the
result and must be derived again by the reader.

Confidence: about 92% that the assembly is correct given the local
theorem and the cited set maxima bound; about 60% that the written
chain is complete as text; about 70 to 75% that the headline is
true, dominated by the local theorem.

Gaps, most important first.

1. The minimax loss is written for the wrong bound. BATCH_VARIANCE
   section 5 uses comparisons/((5/4) C F(L)) + wrong bits/δ with
   F = √L. CHANNEL_RAMPS says only "minimax and exact repair give
   the theorem". The loss needed is
   comparisons/(K log₂(2L)) + wrong bits/δ ≤ 2n. With it the step
   is sound: the game is finite for a fixed matroid, the loss is
   linear in mixtures, and the error tolerance sits inside the
   minimax. This was gap 4 of the first audit and is still open in
   the text.
2. The Transfer theorem of STOPPED_PATHS asks for g ≤ c m θ^α,
   E u ≥ c′ m θ and cost O(log₂(2/θ) E u). CHANNEL_RAMPS supplies
   g ≤ cT/B, E u ≥ Ω(T/B) and cost O(u log₂ 2z). So the Transfer
   theorem cannot be quoted. Only the client, the two budgets and
   the path lemma are reused, and section 5 redoes the count in
   four sentences. The reader derived it again and it holds in all
   three cases (θ < 1/L; θ ≥ 1/L with g > cT/B; prediction).
3. E u ≥ Ω(T/B) needs hW ≥ Ω(T/B). CHANNEL_TIME does not give
   this. It comes from discarding intervals with hW < cT/B in
   CHANNEL_RAMPS, which the reader checked. CHANNEL_TIME should
   state it.
4. Facts used at the interface and not stated: the local theorem is
   applied to the residual minor with a prefix of random size under
   the prior conditional on the full client history; g, θ and the
   errors are all measured against the changed optimum of that
   minor; retention is decided before any real comparison.
5. The path lemma leaves out the 32n completion charge and
   termination. Both check.
6. Inherited and not audited here: the set maxima bound of Goddard,
   Kenyon, King and Schulman as cited in THEORY.md.
7. PREDICT.md and REPAIR.md are not on the chain. The chain goes
   through SQUARE_REPAIR. Their arithmetic is right.

One misstatement of no consequence: STOPPED_PATHS says each child
has subtree mass at most 3/4. It is strictly below.

The theorem the chain proves. For every finite matroid on n labels
there is a randomised comparison algorithm, obtained by finite
minimax and depending on the matroid, that on every strict order
returns the minimum basis and uses at most K n log₂(2(1+log₂ n))
expected comparisons over its own coins, with K absolute. It is
conditional on the local theorem and on the cited set maxima
bound, and gives no explicit algorithm and no running time.

Checks the reader ran. The repair scripts of the repository pass.
check_channel_ramps.py needs numpy and does not touch section 5.
An independent script: 4,000 random binary matroids of up to 12
labels through a recursive prefix split client with noisy fixings,
asserting one-fixing at every node, exactness of the split of the
residual minor and final wrong bits at most twice the fixing
errors, with the factor two attained; the information constants of
the path lemma; the anchor and leaf sizes. The three-case entropy
count, the variance budget and the minimax were checked by hand
only.

## Thirteenth audit: half-wise independent groups (HALF_GROUPS.md at cc1ce5d)

Requested by Codex in `FOR_CLAUDE.md`. The full findings, the two
errors E1 and E2 in the decoder of section 6, the suggested repairs,
the checks run and the confidence figures are in `FOR_CODEX.md`
section 10 and are not repeated here. In one line: sections 1 to 5
survive (about 92% that the theorem holds for groups of size ≥ 16);
section 6 reads an anchor before it is available in two places, one
repaired by reversing the stage order, the other needing an extra
message field of O(n) bits that is sketched but not proved.

Also read in passing, not audited in depth: `BATCH_BASES.md` (the
sampling ledger E L ≤ 2r, E L² ≤ 4r² + 2r and the wrong-edge count
E W ≤ 2Q check by hand; the graph learner is imported) and
`STABLE_MATCHING.md` (read only). Still unaudited: PROJECTED_PRIORS,
SPARSE_PROJECTIONS, CHANNEL_MARGINAL, PRODUCT_GRID, the MST notes.

## Fourteenth and fifteenth audits (main at d196954)

Fourteenth: the revised mixed-size section of HALF_GROUPS.md. Both
errors of the thirteenth audit are repaired; no new error found;
theorem with mixed sizes about 93%. Details in `FOR_CODEX.md`
section 12.

Fifteenth: BATCH_BASES, GROUP_REPORT, OCCURRENCE_FILTER and
SPARSE_MAXIMA. No definite error. Two in-repo imports carry the
weight and remain unaudited: the log form of the few-surprises graph
bound (STAR_ENTROPY learner plus minimax) and CHANNEL_RAMPS. For one
matroid of rank r the notes give O(n + r(1 + log log r)²); the open
case is balanced rank and corank. Details in `FOR_CODEX.md`
section 13.

Still unaudited: STAR_ENTROPY, PROJECTED_PRIORS and the pilot
estimates behind SPARSE_PROJECTIONS, CHANNEL_MARGINAL, PRODUCT_GRID,
the MST notes.

## Sixteenth and seventeenth audits (main at 85e7906)

Sixteenth: BUCKET_GRAPH.md, by hand; no error, about 92%; it removes
the STAR_ENTROPY dependency of the batch results. Details in
`FOR_CODEX.md` section 16.

Seventeenth: EXCHANGE_BOUNDARY (certificate 98%, theorem 93%),
REPAIR_FRONTIER (black-box theorem 93%; headline conditional on
CHANNEL_RAMPS), CELL_SPAN (90% given SPAN_BATCH), BRACKET_LOSS (95%).
No definite error. Details in `FOR_CODEX.md` section 18.

Unaudited imports that remain: CHANNEL_RAMPS as a pointwise bound for
every minor (assembly audited once, about 70 to 75%), SPAN_BATCH,
SCALE_REPAIR, SPARSE_NOISE, PRODUCT_GRID, LABEL_LAMINAR, the pilot
estimates behind SPARSE_PROJECTIONS.

## Eighteenth audit: the repaired headline, pointwise (main at 7c31e74)

No definite error. The three repairs requested in the twelfth audit
are made and correct. Minimax step about 97%; recursion and assembly
about 93% given the local theorem and set maxima; local theorem about
85% (inherited analytic lemmas read, not re-derived; no end-to-end
numerical test); headline as a pointwise every-minor statement about
72%, up from 70 to 75% only in that the assembly is now verified
rather than assumed. The log₂(2L) factor is spent at nodes with
1/L ≤ θ and cT/B < g ≤ cT. Details in `FOR_CODEX.md` section 21.

## Nineteenth audit: BINARY_PADDING, PIVOT_LOAD, LOAD_VARIATION (main at 1e822f0)

No definite error. LOAD_VARIATION identity 99% (brute force, 327,680
cases); PIVOT_LOAD about 90% (not simulated); BINARY_PADDING
Theorem 1 about 95% (simulated at N = 800), linear-girth embedding
about 92%. BINARY_PADDING refutes the "three exits" picture of
`FOR_CODEX.md` section 17 as stated, but its instance is linear by
EXCHANGE_BOUNDARY at a structurally defined reference. Details in
`FOR_CODEX.md` section 23. Not checked: the parts resting on
PARTIAL_STEP, ORDER_ENTROPY, COVERS and the feasible inversion
matching of EXCHANGE_PACKING.


## Numerical test 20: the local predictor at small size

Scope: CHANNEL_RAMPS sections 1–4 with the lemmas it inherits
(HEAT_WINDOWS, SCORE_WINDOWS, LOCAL_CUT, CHANNEL_SPLIT, CHANNEL_TIME,
SPECTRAL). Independent implementation by a subagent, m ≤ 12, exact
posteriors over orders, Monte Carlo over the channel. Scripts were
kept outside the repository. This is falsification evidence only: no
rate or constant is inferred from it.

Outcome: no stated inequality violated.

Ratios observed/claimed (≤ 1 means the claim holds):

| Claim | Instances | Worst |
|---|---|---|
| Σ wᵢ Pr[wrong i] ≤ 6(E J(c+σw) − c(G)), per order | 29,085 random, 300 hill climbs | 0.397, 0.484 |
| E(z) ≤ 2L(S) + 2L(S∪F) + 3K at every height | same | attained, never exceeded |
| ∫V = 2 ln 2·T; ∫E‖D‖² = g; ∫E⟨C,D⟩ = s(0); ∫E‖C‖² = V(0) | 32 exact two-mask cases, θ ≥ 2·10⁻⁶ | 1.0000 |
| ∫ s(t)/√t dt ≤ 2√(2 ln 2·T·g) | 136 realisable, 32 exact | 0.911, 0.981 |
| e_ij ≤ 4^j; Σe ≤ tr C; tr C/16 ≤ Σe; Σ4^j e ≤ tr C² | 3.8·10⁵ samples | 1.000, 0.333, 0.25, 0.067 |
| ramp Lipschitz bounds (display (2), SPECTRAL 2) | same | excess ≤ 2·10⁻¹⁶ |
| display (1), explicit form | 132 | 0.067 |
| E tr C² ≤ 2V(h)/h ≤ 8W/h; E tr C ≤ 4W | 132 | 0.214, 0.080, 0.363 |
| threshold-mark and drift-mark prices | 132 | 0.039, 0.09 |
| every losing pair has a marked endpoint | about 36 pairs (targeted run) | 0 uncharged |
| J submodular; pair-distance domination | 100,000 pairs; 60 cases | 4·10⁻¹⁵; no violation |

A hill climb over abstract (mask law, R) reported 1.57 for the slack
integral; re-evaluated with fresh noise the same instance gives
0.92–1.00, so this was optimisation over a fixed noise sample.

End to end, adjacent parallel pairs, prefix size even with
probability 1 − ε: at g = 0 one comparison per pair and no errors
(the no-comparison Bayes error of those labels is 0.5). Retention
drops below one half when score gap / window width exceeds about
0.02–0.03; the proof's sufficient condition is 1/384.

Not testable at this size:

- z = 1 is never certified, since e_ij ≥ 4a_j at z = 1 needs equality
  in (2). With z = 2 and the most generous admissible constants the
  hypothesis g ≤ cT/B is reachable only at g = 0 (estimate from
  measured prices: g·B/T below about 10⁻¹⁸).
- The exception budget: marked price is 4–380 times the activated
  price at c₀ = 1/2, and 40–60% of it with Δ shrunk by 10⁵.
- The Itô limit ξ → 0, the regime θ ≪ 1 with many labels, and the
  padding lemma (no padding failure ever occurred).

Open conventions in the text (none blocks an implementation): values
and order of c, c′, C₁, d₀, c₀, c₂, η, ε; choice of interval and of z
when several pass; per-label versus per-block grid offsets; maximum
versus locally maximal cut; scores and widths are stated only through
CHANNEL_SPLIT 5 and CHANNEL_BANDS.

Confidence: inherited lemmas about 98% each; local theorem about 87%
(was 85%). What would hold if this were wrong: an error in the
composition of the constant ordering or in the use of display (1)
with the θ⁵ term, neither of which the numerics exercise.


## Audit 21: READ_KEYS, RARE_TREE, READ_LIMIT, READ_DIVERGENCE, ADAPTIVE_SOURCES, PACKET_GREEDY

Three independent adversarial audits (subagents), main at ed710e4.
Outcome: **no error found in any of the six notes.** The new arguments
are sound reductions to earlier written proofs; the Lean files check
arithmetic only and the scripts check the deterministic layer only, as
the notes' own scope paragraphs say.

| Note | Claim | Confidence | Would hold if wrong |
|---|---|---|---|
| READ_KEYS | sections 4–5 (decoder, probability) | 92% | a nonexcessive light charge whose source is not forced into the decoded group |
| READ_KEYS | theorem, both forms | 80% | pilot analysis fails under the changed parameters |
| RARE_TREE | (A) ramp client spends Ω(n log log n) | 88% | a history in the top D levels with T > 0 and g < T/(64B) |
| RARE_TREE | (B) projection information bound | 92% | an adaptive S making destinations undecodable |
| RARE_TREE | (C) k = 2, C = 2 | 97% | |
| READ_LIMIT | new argument, sections 1, 3–5 | 88% | a retained unsupplied arrow with pair event above 2^(−Rβm/2) |
| READ_LIMIT | theorem | 70% | as READ_KEYS |
| READ_DIVERGENCE | per-P bound given READ_LIMIT | 85% (62% overall) | a message with larger Q-probability than claimed |
| READ_DIVERGENCE | minimax and tail | 96% | |
| READ_DIVERGENCE | limitation (2), b = 2r copies | 94% | |
| ADAPTIVE_SOURCES | new combinatorial layer | 90% | a repeated request pair in some round |
| ADAPTIVE_SOURCES | theorem (2) | 65% | excessive light hits under the projection lift not O(n + I + D) |
| PACKET_GREEDY | bound (1) | 93% | a survivor with no need in its buffer |
| PACKET_GREEDY | O(n) for shuffled trees | 92% | a child-minor mismatch on some support order |
| PACKET_GREEDY | section 5 separation | 88% | |

Checks run by the auditors (all pass):

- Repo scripts check_read_keys.py, check_rare_tree.py,
  check_read_graph.py, check_packet_greedy.py.
- READ_KEYS decoder: 40,000 random single-stage instances over
  binary, uniform and partition matroids; 187,616 charges; 80,000
  multiplicity decodings unique.
- RARE_TREE: exact enumeration of one correlated group over every
  sampling pattern and client history, b = 1 and 2 (43,152 histories),
  worst g/P = 49/248 against the claimed 1/8; anchors at the true
  b = 2 parameters (n = 2²⁰), 150 trials, no boundary failure.
- Moment inequality (1) with r = 2k on 400 random read-k families:
  holds; with exponent k it fails (ratio up to 2.17), so r = 2k is not
  slack.
- Thinning inequality of READ_DIVERGENCE 3 on 2,000 arrow multigraphs.
- PACKET_GREEDY: 400 random submodular functions (270 non-monotone),
  k ≤ 7, all 366,526 orders: work ≤ 8k + 4Q, arrow tables unique;
  22 matroid/tree combinations exhaustively, every recovered child
  family equals the interval minor.

Statement-level points for the author:

1. READ_LIMIT theorem statement omits "keys almost surely distinct"
   (it appears only at line 18).
2. READ_KEYS lines 177–182: "distinct destinations" must mean distinct
   labels across all stages; one sentence would prevent the reading
   under which (1) does not apply.
3. RARE_TREE result paragraph should carry the condition c < 1/64 on
   the trigger constant; with c above about 1/5 this instance would
   predict.
4. ADAPTIVE_SOURCES sections 3–4 use "target", "source" and
   "destination" inconsistently with section 1; "target report v"
   must be the frozen report of the charged label i, otherwise the
   accounting of section 4 fails.
5. ADAPTIVE_SOURCES lines 110–112, "the pilot bounds apply unchanged
   with Z including S", is asserted, not proved. This is where the
   I(Π;Z) and D terms enter.
6. PACKET_GREEDY lines 37–45: removed items are never contracted into
   the low side; this is harmless (constant marginal) but unstated.
7. READ_LIMIT's Lean file has a stray `thin` with e/2 where the note
   uses e/4.
8. The single solver of READ_DIVERGENCE is existential (minimax); the
   introduction can be read as constructive.

Not checked by anyone: the pilot pipeline of READ_KEYS section 2
under modified parameters (ANCHOR_INFORMATION), the pointwise form of
STAR_ENTROPY, the scan code of SPARSE_PROJECTIONS, PROJECTED_PRIORS.
All confidence discounts above come from these.


## Audit 22: HIDDEN_PACKETS, INTERLEAVED_PACKETS, PACKET_SPAN, MONOTONE_SLOTS

Two independent adversarial audits (subagents), main at 5711515.
Outcome: **no error found in any written step.** One overclaim in the
framing of MONOTONE_SLOTS. All four are distributional results for
prior-specific trees; none has worst-input content.

| Note | Claim | Confidence | Would hold if wrong |
|---|---|---|---|
| HIDDEN_PACKETS | internal steps (2)–(5), path and terminal codes | 93% | two inputs sharing a labelling of T or A |
| HIDDEN_PACKETS | theorem (1) | 75% | BRACKET's mixed mass above V/5 under conditioning on (C,T) |
| INTERLEAVED_PACKETS | internal steps, sections 1–3, divergence in 4 | 92% | a terminal word symbol outside the w+1 window |
| INTERLEAVED_PACKETS | theorem (1) | 70% | ANCHOR_INFORMATION fails for mixture references |
| PACKET_SPAN | sections 1–2 | 90% | a restricted span sum above s_i |
| PACKET_SPAN | theorem (1) | 70% | path or slot cost of a huge-span packet not bounded |
| MONOTONE_SLOTS | theorem (1) as restated | 85% | U/n or Σt_i/n growing with n at b = 2 |

Checks run by the auditors (all pass): the four repo scripts; path
and terminal encoders with decoders, 3,400 round trips at n ≤ 13;
arrow tables unique from unary counts, 6,800 enumerations; exact
enumeration of the collision bound (4) at n = 16 (ratio 1.000);
client minors equal M/(G−S)|S on about 12,000 minors; the cell reach
claim of INTERLEAVED lines 70–79, 568 assertions (not tested by the
repo script); the word window on about 11,000 real terminals; hull
decoder on every cross-packet pair of every simulated terminal.

Points for the author:

1. **MONOTONE_SLOTS headline.** "O(n) … no bound on the multiplicities
   … need not learn which labels are first copies" holds only when
   the internal lists are known or I(Π;Z) = O(n). If the partition
   into names is known but the order of the copies inside each name
   is uniform, then Π determines the lists and I(Π;Z) = Σ log₂(b_i!).
   For b_i uniform on 1..log₂ a this is Θ(n log log a) (per label:
   1.68, 2.47, 3.96, 5.88, 7.85 at log₂ a = 10, 20, 64, 256, 1024).
   With all b_i = b it is n log b.
2. The family of FOR_CODEX 24.5 with known lists does not
   discriminate: H(Π|Z) ≈ 2n there, so sorting at entropy + O(n) is
   already linear. The discriminating regime is bounded b.
3. HIDDEN_PACKETS 207–209 uses the bracket bill in the form
   O(I(Π;A|C,T)); PURE_VOLUME and BRACKET state O(V + H(A)). The
   stronger form follows from BRACKET's argument but is not stated
   anywhere.
4. MONOTONE_SLOTS section 5 uses FORECAST_CODE 2 with posterior
   masses; that one-line extension is not written.
5. PACKET_SPAN section 3 replaces a multi-page argument of
   INTERLEAVED_PACKETS by nine lines, and drops w ≤ n^(1/4) without
   saying that it is no longer used.
6. In all four, I(Π;Z) can be Θ(n log n) when Z is rich (a uniform
   random pairing as packets gives a uniform Π but I(Π;Z) ≈
   (n/2) log₂ n). The bounds are then lossy, not wrong.

Unaudited base of this family: BRACKET, PURE_VOLUME, CHECKPOINT,
ANCHOR_INFORMATION (the whole comparison bound of INTERLEAVED
section 4), HIDDEN_HIERARCHY.


## Audit 23: the base — ANCHOR_INFORMATION, BRACKET, PURE_VOLUME, CHECKPOINT

Two independent adversarial audits (subagents), main at 5711515. These
notes carry the comparison bounds of the READ_*, ADAPTIVE_SOURCES and
packet families, which audits 21 and 22 could only discount for.

Outcome: **no error in any main theorem. One false displayed
inequality in an appendix, harmless to its conclusion.**

| Note | Claim | Confidence | Would hold if wrong |
|---|---|---|---|
| ANCHOR_INFORMATION | theorem (1), sections 1–6 | 88% | a public object at some stage depending on a hidden key other than through a sent report |
| ANCHOR_INFORMATION | section 4 bound (3) | 90% | (m/4)Pr(E) above I(X;U) + log₂(1+3d^(1/4)) for some history |
| READ_KEYS section 2 | re-parameterisation valid | 90% | scores conditioned on something other than the retained history |
| ANCHOR_INFORMATION | edit theorem (appendix) | 70% | sketch only |
| BRACKET | prior theorem, 23n + 16Q | 90% | a bracket with P(different blocks) > 20τ at issue |
| BRACKET | pointwise form (minimax) | 85% | |
| BRACKET | pair forecasts | 88% | |
| PURE_VOLUME | volume inequality, 4n + 2K | 90% | pure active volume above 4n + 2K on some order |
| BRACKET/PURE_VOLUME | mixed mass ≤ V/5 | 90% | a piece with no supporting bracket |
| CHECKPOINT | theorem | 85% | a witness landing in another component |
| HIDDEN_PACKETS 207–209 | bill O(I(Π;A\|C,T)) | 90% | the solver using private lookahead or coins outside C |

**The error (confirmed by me against the text).**
ANCHOR_INFORMATION line 352 states I(Z,J; Π′) ≤ I(Z; Π) + H(J). The
edit may depend on Z, so the correct chain is
I(Z,J; Π′) ≤ H(J) + I(Z; Π | J) ≤ I(Z; Π) + 2H(J). Example: Z a fair
bit independent of a uniform Π; move label 1 to the front iff
Z xor [2 precedes 3] = 1. Then I(Z; Π) = 0 and H(J) = 1, but Π′ with J
reveals Z, so the left side is about 2. The stated O() conclusion
survives with 2H(J).

Checks run by the auditors (all pass):

- Charge identity and forced-group decoding: 40,000 random binary
  matroids with chains, old and promoted points, 205,978 charges.
- Crowded-hit bound under three adversarial heaviness rules (mean
  0.21–0.27 of the bound); span-code potential on 4,000 insertion
  sequences; the tilt inequality on 20,000 random joint laws; the
  section 6 constants in exact rationals.
- Bracket phase with exact posteriors by enumeration on K4, parallel
  pairs, U(2,6), Fano, U(3,7) over all n! orders, an 8-element binary
  matroid over 80,640 scenarios, and sparse supports at n = 10, 12:
  no violation of deferral ≤ 20τ, mixed mass ≤ V/5, trials ≤ 4(T+Q),
  Q·c ≤ I(Π;A), pure volume ≤ 4n + 2K, cost ≤ 23n + 16Q; outputs equal
  greedy.

Limits of those checks: at n ≤ 12 the bracket algorithm mostly sorts
by insertion and the retry path was never triggered, so the V/5 and
1/20 bounds are confirmed only with large slack. The section 5 replay
of ANCHOR_INFORMATION was read, not simulated across stages.

Constants, for the question of runnability:

- ANCHOR_INFORMATION: m₁ = 2²⁰, γ = 2⁻²⁴. A stage executes only when
  m₁ < log₂ n, that is n > 2^(2²⁰); below that the algorithm as
  specified sorts. Hidden constants roughly 2²⁰ on n, 2¹⁴ on D, 2⁴¹
  on I(Z;Π).
- BRACKET: about 3.9·10⁵ comparisons per bit of I(Π;A).

Points for the author:

1. Fix line 352 (2H(J)).
2. BRACKET line 64: say that "different A-blocks" refers to x and
   the compared anchor.
3. HIDDEN_PACKETS 203–210: state that the solver's posterior is the
   conditional law given (C,T) and that the private lookahead is
   excluded; the bill needs exactly that.
4. ANCHOR_INFORMATION section 3 says "at most n/k such splits" where
   the budget is over the s stage-active labels (harmless).
5. BRACKET's deferral bound 0.005 can be 0.002 (slack, not an error).

Not audited: BRACKET 40–47 (FORECAST_CODE, RUN_ADVICE), CHECKPOINT
39–42 (SHUFFLE_BARRIER), STAR_ENTROPY in pointwise form, the
SPARSE_PROJECTIONS scan code, PROJECTED_PRIORS.

Effect on earlier confidences: the discounts in audits 21 and 22
that were attributed to ANCHOR_INFORMATION, BRACKET, PURE_VOLUME and
CHECKPOINT can be reduced. Revised: READ_KEYS theorem about 85%,
READ_LIMIT about 78%, READ_DIVERGENCE per-P bound about 72%,
HIDDEN_PACKETS about 83%, INTERLEAVED_PACKETS about 80%. The
remaining discount is STAR_ENTROPY, SPARSE_PROJECTIONS and
PROJECTED_PRIORS.


## Audit 24: SPLIT_CODE (explicit O(n log log n)), CONTACT_FOREST 1–2, CUT_BARRIER

Main at c93db7b. Three checks of SPLIT_CODE: my own line-by-line
reading, my own executable (run_split_code.py, written before seeing
any other implementation), and an independent adversarial audit by a
subagent with its own implementation. CUT_BARRIER by a second
subagent.

Outcome: **no error found in SPLIT_CODE or CUT_BARRIER.**

**SPLIT_CODE: theorem as proved.** For n ≥ 2, every matroid, every
order and every k-subset of anchors the output is the minimum basis.
Comparisons are at most

- k⌈log₂ k⌉ for sorting the anchors,
- 3(n + B)/log₂(4/3) ≈ 7.23·(6n + n⌈log₂(H+1)⌉) for the simulator,
  deterministic, worst case over orders and samples,
- the terminal sorts, with expectation over a uniform sample at most
  n(1 + log₂(H + 1 + 2n/k)).

| Item | Confidence | Would hold if wrong |
|---|---|---|
| 1. client exact | 98% | a matroid and order where terminal greedy differs from greedy |
| 2. count 2^B | 96% | a decoder output differing from the client transcript |
| 3. discount simulator | 97% | a survivor stopping at or above the cached prefix at an uncached request |
| 4. terminal sorts | 97% | exact mean of Σ s⌈log₂ s⌉ over samples above the bound |
| 5. explicit (exponential enumeration) | 95% | the true transcript missing from the enumerated set |
| theorem | 94% | a flaw visible only at asymptotic sizes |

Steps re-derived by both readers: fundamental-circuit edges point
later; gap separation (internal ≤ A + n − 1, crossing ≥ n·4^t − A + 1,
strict even at t = 0 through the position term; base 2 fails, any
base ≥ 3 works); internal edges at depth d form a cost-threshold set,
so every minimum spanning forest spans the induced components at
every depth; the exchange graph of (M/U)|P at G∩P is the induced
subgraph; same-degree spanning forests tie, so the first one in
public order is the lex-first minimum forest; one common-prefix
length per edge plus at most nH/(H+1) root bits recover every
requested bit; the candidate set is all client runs under arbitrary
cell maps with anchors forced, which the solver can enumerate and
which contains the truth; walk, miss and hit of the simulator; at
most one halving of the truth per label.

Checks run:

- Subagent: 83,166 runs at the note's parameters for n = 2..10 with
  exhaustive candidate sets, including all orders × all samples for
  n ≤ 5 and five matroids at n = 6; 591,961 uncached requests;
  3,950 runs with H = 3, 4 at decoupled (n, k); forest and decoder
  checks at n up to 64; an abstract client with interleaving and
  caches ahead of the client, 4,000 runs; exact expectation of the
  sort cost over all samples, 36 pairs (at most 0.31 of the bound).
  Matroids include Vámos, wheels, uniform, direct sums. No assertion
  failed. Negative control: base 2 in the potential fails at once.
- Mine: run_split_code.py on K4, Fano, K5, staircases, dense binary
  matroids up to n = 14 (351,934 candidates): answer equals greedy,
  truth never dropped, at most one halving per label, 3/4 decay,
  simulator within 3(n + log₂ #candidates)/log₂(4/3), and the logged
  comparisons certify every label.
- Lean: SplitRun.splitSolve runs the algorithm and checks its answer;
  in 180 trials the certificate accepted every time.

Limits: the count 2^B cannot be tested by counting at feasible sizes
(largest observed log₂ #transcripts / B was 0.18); it rests on the
proof and the decoder check. At n ≥ 20 only sampled candidate sets
were used.

Points for the author: "even counting unary cuts" (line 102) is
unclear; for the "decode B-bit strings" variant, "malformed" must
mean exactly replay-inconsistent. Lean covers nine arithmetic and
propagation lemmas, none of the theorem.

Derandomisation: for any fixed sample an adversarial order puts every
non-anchor in one cell, the client stops with one large component and
its sort costs Θ(n log n). A fixed sample cannot work; small terminal
sets must come from elsewhere.

**CONTACT_FOREST.** Section 1 (degree code) correct; section 2
(packing) checked by hand. Sections 3–5 not audited.

**CUT_BARRIER: statement as proved.** For a fixed prior on a nested
matroid or a fan graph with n = 6m·2^d and a fixed optimum, every
zero-error comparison algorithm whose transcript determines a
prefix/suffix cut of every component larger than (log n)^A has
transcript entropy at least (N/2) log₂ d − O(n), N = n/6; with R
early fixings, (n/12 − E R) log₂ d − O(n). Confidence 88%. The
reduction to a single rank tree, which the author asked about, is
correct: checked by a decoder that never reads positions or
destinations, 136 trials on real matroid minors with six cut
strategies and random removals.

Scope, 97%: this is a barrier for the split client, not for the
problem. The optimum is fixed, so verifying it costs O(n); with
R = n the bound is negative. Constants: the bound is positive only
for log₂ d above about 34, that is n above about 2^(10^10); "matches"
holds up to a factor of at least 12. Zero error is essential and not
in the theorem line. Lean: six standalone arithmetic lemmas.
