# How much of the order must a sample see?

[Exact hidden prices](ATOM_BARRIER.md) can be expensive even when a
nearby rank is easy. Can a few rounds of comparisons always find a
good **approximate** rank? Here are two limits and a positive result.
Write k for the number of wrong membership bits, allowing arbitrary
output size.

On binary matroids supplied as two disjoint bases, after R rounds of
[unordered selections](../lower-bounds/SELECTION_BARRIER.md) with linear expected
total quota, including ordinary comparisons, the following can happen.
Fix any δ > 0 and fixed R. For all sufficiently large dimensions there
is an input distribution on which:

1. Choose a sample S after the rounds and receive **all comparisons
   with at least one endpoint in S**, free. Even with arbitrary shared
   postprocessing,

       E k + E|S|/2 ≥ (1/4 − δ)n.                              (1)

   We can also give the answers to an extra linear expected number
   of comparisons chosen at the same time as S. If centres in S
   are instead chosen sequentially, each seeing previous star
   answers, replace E|S|/2 by E|S|. Extra pairs still have to be
   specified before the stars.
2. After the rounds choose any surrogate rank in the
   [constraint sampling model](ATOM_PILOT.md), with visible
   blocks of bounded size. Write k for the symmetric difference
   of its true greedy answer from the target. Even with supports
   chosen in hindsight for the surrogate optimum,

       E k + E W∞ ≥ (1/4 − δ)n,    W∞ = Σ_j max_b |a_bj| ≤ W.    (2)

   The maximum uses only visible blocks b. This permits changing
   the full rank function, arbitrary hidden complexity and either
   polarity (reverse the order and complement the surrogate output
   in the dual case).

The distribution can depend on the fixed linear budgets. Bounds
also hold with expected total squared block sizes O(n). Thus the
small-error, small-W criterion at the end of ATOM_BARRIER cannot
hold with this bounded-round preparation. And (1) obstructs the
actual sample predictions even if their analysis uses no prices.
All block-forced answers can be computed from the stars plus the
within-block orders. The statements do not limit further adaptive
comparisons among nonsampled labels, e.g. inside a repair algorithm.

## A deterministic window inequality

Consider a single surrogate, its true greedy basis B and supporting
vectors as in the sample lemma. Split the order into any consecutive
windows. Take the greatest minimising hidden sets z₀,z₁ at the two
endpoints A ⊆ D of a window, i.e. before and after the window.
These sets are nested by submodularity. With z₁ frozen, scan the
window using local visible increments only. Each block needs its
own internal order and the sets at the endpoints. No interleaving
information inside the window is required.

**Every local win is a real surrogate win.** Indeed at step X+x
take its greatest minimiser z, contained in z₁. Reusing z before
the step gives a lower bound on the actual rank increment by the
visible increment at z. Diminishing returns gives the assertion.

Let u_b = −a_b, nonnegative since F_b(∅,z)=0. Suppress intersections
with b. The deficit d_b in block b is

    |B ∩ b ∩ (D−A)| − (F_b(D,z₁) − F_b(A,z₁))
      ≤ u_b(z₁) − u_b(z₀).                                    (3)

Indeed the support is tight at both endpoints, and F_b(A,z₁) ≤
F_b(A,z₀) by diminishing returns from empty visible input.
This also covers a window containing no member of b.

For each window choose the block with largest deficit. Summing (3)
charges every newly activated bit at most once, giving

    Σ_windows max_b d_b ≤ W∞.
    Σ_windows (Σ_b d_b²)^(1/2) ≤ W.

The second bound uses the Euclidean triangle inequality within a
window. In particular, if the window consists of a sensitive adjacent
pair x,y in different visible blocks, it spends at least one unit
of W∞. Sensitivity means swapping the pair changes the surrogate
basis. Both labels can go first and win, but only one wins. The
frozen scan is independent of the interleaving and included in
both possible answers, so it takes neither. Alternatively at the
end minimiser remove x. Rank stays unchanged, forcing zero local
increment for x since y is in a different block.

**Positive consequence.** If given all comparisons incident to an
independent rate-p sample, 0 < p ≤ 1, and all within-block orders,
the expected Hamming error from the surrogate answer is at most
√(2/p) W. Use each sampled label as a singleton window and the
unsampled gaps as the other windows. With at most l participating
blocks in a window of length l, (3) charges newly active bit j
at most √l times the Euclidean norm of column j. Its activation
position in the full order is fixed before sampling. The expected
size of its window is at most 1 + 2(1−p)/p by the two geometric
tails. Apply Jensen and sum. There is no assumption about comparable
sizes of different windows. This is an information guarantee.
Learning all star answers can itself be expensive. The constraint
sampler instead implements a related bound via one recursive solve.

## Hide one more split

Use the [guarded cube distribution](GUARDED_CUBES.md) on
n=2^(d+1) labels. Each subset U of d coordinates gives the two
binary columns a_U=e_U and b_U=Σ_{V⊆U} e_V. Apply the first R
random guarded splits of that proof, leaving dimension t, a large
constant. Use intermediate dimensions floor((log₂ d_i)/2) and
split directly to t in the last round. After these rounds, inside
each surviving t-cube independently choose **one** uniform free
coordinate j. Split lexicographically on the other t−1 coordinates,
without further guards. This last split is hidden from the strategy
when it chooses its sample, local pairs or surrogate.

As usual the full reference tree, including the last split, is
defined even at removed indices. At each final four-label block
with U missing j and V=U+j, put

    a_V,  (a_U and b_V in fair random order),  b_U.

Omit moved guards. These rules preserve the fixed order inside
each original pair. At intact undamaged blocks the slice contracts
earlier labels and gives exactly the reference ranks. In particular
the earlier of a_U and b_V wins and the other loses. Call this the
middle pair. Flipping its fair coin changes only one comparison.

Here are the exception counts to clarify the timing of the last
split. The [selection exposure bound](../lower-bounds/SELECTION_BARRIER.md#boundedly-many-batches)
discards expected reference volume at most

    Σ_i 2^(d_{i+1}+1) d_{i+1} E Q_i / (η_i d_i),

where Q_i is quota and η_i the probability of a guard in one
direction. For fixed positive η_i, t, R and expected linear quota
this is o(n). Conditional on the exposures, inside every undiscarded
parent the last coordinate and final orientations still have their
original laws. Every earlier query either missed its interior or
needed only a fixed within-pair comparison. By the [rank loss
argument](GUARDED_CUBES.md#what-moving-guards-does-to-the-matroid),
guard damage costs at most 12|H| more labels, with E|H| ≤ 2nΣη_i.
Apply this at **four-label** blocks, not t-cubes. The damage test
uses just the sets at block boundaries, independent of the middle
coin. Choose Ση_i sufficiently small. We may thus work with
n/4 middle pairs up to an arbitrarily small expected linear loss.

A fixed extra comparison in a surviving cube has probability at
most 1/t of comparing a middle pair. Its endpoints must differ
in exactly the chosen coordinate and have the right roles.
This accounts also for all pairs inside proposed visible blocks.
Take t sufficiently large compared with the linear budgets and
1/δ before sending d to infinity.

## The sample charge

For S chosen before the hidden split, each a_U in an undiscarded
cube has chance (t−q)/t of being a middle endpoint, where q counts
the ones of U among the t free coordinates. For b_U it is q/t.
Count all reference labels, even guards, to upper bound hits.
Summed over a whole cube the excess over 1/2, keeping only positive
excesses, is at most the number of labels divided by 2√t. Indeed
the uniform index has q of variance t/4. Thus in expectation S
touches at most E|S|/2 + n/(2√t) of the surviving pairs. This
argument allows arbitrary dependence of S on the transcript.

Every untouched good pair outside the extra comparisons contributes
one expected wrong bit. Conditional on all other coins its two
orientations yield identical observations and opposite membership
bits. This proves (1). For adaptive centres, simply count one
possible hit per centre. Until the first hit on a pair, both flips
take exactly the same path, so an unhit pair still costs one.

## The surrogate charge

Condition on the earlier transcript and the fixed surrogate.
For a good middle pair in different visible blocks, its sensitivity
in the surrogate depends only on the preceding **set**, unchanged
by the flip. If insensitive, both orientations give the same
surrogate answer and cost one bit on average. All sensitive pairs
together cost at most W∞ in number by the disjoint window bound
on the realised order. In the dual scan the pairs are still
adjacent, and the complementary target flips in the same way.
This proves (2) after the same exception counts. No fixed choice
of hidden supports across the two flips was needed.

For any fixed positive improvement over the right sides, the same
proof requires Ω(n log⁽ᴿ⁾ n) expected quota in the preparation:
the intermediate exposure coefficients are O_R(1/d_{i+1}) and
the last is O_{R,t,δ}(1/d_{R−1}). The linear-budget round schedule
from GUARDED_CUBES also applies with constant t at the final
guarded split.

[Lean](../../LinearMatroid/AtomWindows.lean) checks the window arithmetic,
the sensitive-pair charge from the rank and support equalities,
packing along a nested chain, and the two-flip error identity.
The probabilistic and asymptotic arguments are written proofs.
