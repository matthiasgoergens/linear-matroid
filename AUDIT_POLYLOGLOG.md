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
