# Many independent copies, few majority predictions

How much does [freedom](PILOT_FREEDOM.md) tell us about sampling?
A label can have thousands of independent copies when tested alone.
The extra rank supporting those copies may be **the same rank for
every label**. This can happen around an arbitrary optimisation problem,
even if we get to choose the better of the matroid and its dual.

## Statement

Start with any matroid M on n > 0 labels partitioned into two supplied
bases X and Y. Choose integers s ≥ 1 and k ≥ 0. Add 2(d+k) labels,
where d = O(s² log(2n)), preserving a partition into two supplied bases.
Write N for the result. The following hold.

* With a prescribed order on the extra labels around the original
  order, the optimum of N restricted to the originals is the optimum
  of M. No extra comparisons are needed.
* In each orientation there is a single exact singleton presentation
  supporting k independent copies of **each** label in isolation.
  Thus both freedom and cofreedom are at least k everywhere.
* For **every** order and **every** exact [block presentation](BLOCK_PILOT.md#result)
  in either orientation, the expected number of labels predicted in by
  forced majority is at most

      (s+5)(k+d) + number of labels in blocks larger than s.

  In detail, choose the presentation before sampling, even with knowledge
  of the order. Sample blocks independently with probability 1/q, q ≥ 3.
  At each label force its own block in, and predict membership if at
  least ⌈q/2⌉ of its q copies win greedy in the resulting sample.
  The bound even allows any matroid on replicas inducing N (respectively
  its dual) on first copies and symmetric under independently permuting
  each block's replicas. This includes the scaled rank test by the
  [replica argument](PILOT_FREEDOM.md#a-pilot-is-an-extension-by-copies-of-whole-blocks).

For fixed block size and k = ⌈log₂ n⌉ this gives O(log n) expected
positives. With s = ⌈log₂ n⌉ and the same k, the bound is o(n) whenever
Σ |B|² = O(n), since the last term is at most Σ |B|²/s.
Even Σ |B| log₂(1+|B|) = O(n) suffices, dividing by log₂(1+s).
For any fixed block size and ε > 0 one can instead take
k = ⌊εn/(2(s+5))⌋ to get **linear** freedom in both directions and
at most εn expected positives for all sufficiently large n.

Every basis has half the labels. Each positive can improve on guessing
the empty set by at most one bit. Running both orientations and choosing
afterwards costs at most a factor two in this improvement bound.

## Put short descriptions of the labels into circuits

For each side X,Y choose D = ⌈16(s+1)² ln(2n+2)⌉ subsets of that side.
For every x on that side and every list L of at most s other labels on
it, require at least s+2 indices containing x and avoiding L.
Take independent subsets with inclusion probability 1/(s+1).
A test succeeds with probability at least 1/(e(s+1)). For the number H
of successes, the probability of failure is at most

    2^(s+1) E[2^(−H)] ≤ 2^(s+1) exp(−D/(2e(s+1))).

Multiply by at most n(n+1)^s tests to get less than one. Fix any
successful family by unweighted search. Repeated supports are fine.
Index the combined list by j = 1,…,d with d = 2D, and call it S_j.

Add a fresh probe p_j freely on the closure of S_j for every j, giving
M₁. For clarity, a single such extension gives A+p rank
min(r(A)+1, r(A ∪ S)) and leaves old ranks alone. Indeed minimise
r(A ∪ (S if b else ∅)) + [p present and b off] over one bit b.
The first term is submodular by monotonicity and submodularity of rank
(the union map preserves joins and sends meets into intersections).
The penalty is submodular too. Minimisation preserves submodularity,
and visible increments are zero or one. For independent S this makes
S+p a circuit, by testing deletion of each member.

Write P for the probes. X,Y are still bases, so X ∪ P and Y ∪ P are
bases in M₁*. In M₁* add fresh probes z_j on S_j ∪ {p_j} by the same
rule. These supports are independent. Call the resulting matroid H*
and its dual H, and write Z for the second probes. Then

    H/Z = M₁,      H/Z \ P = M.

Z is independent in H since deleting Z preserves full rank in H*.
In the basis X ∪ P of H* replace p_j by z_j for all indices assigned
to X. Each missing p_j is spanned by S_j and z_j, so the result still
spans and has basis size. Do the complementary replacements in Y ∪ P.
The two bases partition the labels and hence are bases of H too.

For binary input we can keep H binary. At each extension use the sum
of the support vectors over GF(2). Only the indicated circuits and
unchanged old restrictions are needed. The next optional step makes
no representability promise.

## Give every label k units of freedom

Add disjoint sets C,E of k labels each. On A ⊆ C, U ⊆ H, V ⊆ E put

    r_N(A ∪ U ∪ V) = min(|A|+|U|+|V|, k+r_H(U)+|V|, k+r_H(H)).

This is an exact singleton presentation. For a hidden subset W of all
labels use g(∅) = 0 and otherwise

    g(W) = min(k + r_H(W ∩ H) + |W ∩ E|, k+r_H(H)).

This is monotone submodular by adding k times the nonempty indicator
to a rank plus a modular function and capping. Charge one for each
present label outside W. For visible set F, the empty choice costs |F|.
Any nonempty W costs at least g(F), since adding F to W raises g by
at most |F − W|. Taking W = F proves the formula. With only copies of
one label present the empty choice pays their number and every other
choice costs at least k. This proves the freedom claim.

The dual rank formula gives exactly the same construction on H* with
C and E interchanged. Adjoin C to one supplied basis of H and E to
the other to get two bases of N. Contracting C and deleting E recovers
H. For minimum weight put the labels in the order

    C, Z, originals in their given order, P, E.

C and Z win, and the originals then span the remaining rank. This
proves the readout.

## Why every exact presentation has the same difficulty

Use first replicas for all sets below unless specified. Take the
context T = C ∪ Z in N and T = E in N*. After contraction of T the
probe circuits above survive on the relevant restriction. Discard
from the count for now all extra labels, large blocks, and originals
in small blocks meeting T. This costs at most 2(k+d), the displayed
tail, and (s−1)|T| respectively.

Fix a remaining original x. Use its own side, say X. In the primal
use circuits S_j + p_j and in the dual S_j + p_j + z_j. Keep those
containing x but no other label of its block. Their intersection is
exactly {x}. Indeed exclude all other original blockmates on X and
any one additional unwanted label of X. At least s+2 indices qualify
before checking the probes, and at most s−1 indices are spoiled by
probe blockmates. Thus there are multiple distinct indices, excluding
any common probe. Other originals outside X are absent automatically.

For each such circuit L put A = T ∪ L. Count the members of A in
the independent set I consisting of T together with X in the primal
or X ∪ P in the dual. Write p(A) = |A ∩ I|. Then A has rank p(A),
since the circuit has just one member outside I. Moreover A spans
the entire replica class K of x. Indeed A − x spans x, and permuting
its block's replicas fixes A − x pointwise.

The equality r(A ∪ K) = p(A) persists under intersection. Apply
submodularity to A ∪ K and B ∪ K. The two resulting ranks are at
least p(A ∩ B) and p(A ∪ B), whose sum is exactly p(A)+p(B).
Intersecting all witnesses gives

    r(T ∪ K) = r(T) + 1.

Now take an ordinary sample. If u remaining originals actually reach
threshold t = ⌈q/2⌉, they have at least tu independent winning copies.
Their combined rank is at most |T|+u by the last equality and
submodularity. Thus (t−1)u ≤ |T|. For each label the ordinary success
indicator equals the forced indicator times its own sampling coin,
independent of the forced indicator. Consequently expected forced
successes are at most q|T|/(t−1) ≤ 4|T|. Adding back the discarded
labels gives the claim.

[ProbePadding.majority](../../LinearMatroid/ProbePadding.lean) proves
the intersection and packing argument through qu ≤ 4r(T) in Lean,
given tight witnesses and the independent winners inequality. The
construction and the sampling calculation are paper proofs.

## What this rules out

A universal algorithm must cope with this family. Conversely solving
it suffices by [reduction to two bases](../structure/SHARED_PADDING.md).
For sublinear overhead even an expected error fraction strictly below
0.174 suffices, by taking enough copies in that reduction, ignoring
extra predictions, and applying [ticket repair](../repair/TICKET_REPLAY.md)
(solve bounded sizes directly).

This rules out using the raw majority bits as that predictor. It
does not bound information in the transcript. Indeed the
embedding has a cheap escape for approximate prediction.

## Strip the context without pricing it

Suppose we identify a set F to set aside using only the unweighted
structure. On the remaining labels U, run greedy with their true order
in any minor obtained by deleting and contracting F. Its answer and
the actual winners in U are both sandwiched between the answers on
N/F and N \ F. At each label the earlier set is between the earlier
U labels alone and those labels together with F, so diminishing returns
gives both inclusions. The sandwich has width exactly

    r(U) − (r(N) − r(F)) = λ(F) ≤ |F|.

Thus any prediction on the chosen minor transfers with at most λ(F)
extra mistakes on U. In this construction take F to be all extra
labels and choose M as the minor. Even guessing all of F arbitrarily
costs at most 4(k+d) additional mistakes overall, **for every order**.
In the comparison model we can search for a decomposition for free,
without knowing the original embedding. This does not by itself save
comparisons on the remaining arbitrary core.

[Small binary checks](../../scripts/check_probe_padding.py) exercise
the two bases, dual rank, greedy readout and circuit intersections
with every possible single blockmate.
