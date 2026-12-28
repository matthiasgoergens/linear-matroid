# How closely can a path relaxation follow a reference basis?

[Arbitrary transcripts and auxiliary matroids](../ideals/IDEAL_LIFT.md) admit
the same minimax formula when the relaxation can be chosen freely.

Fix **any** basis B of a matroid M and an ordered partition into price
buckets. All orders inside a bucket are allowed. We minimise and use
strict priorities. A possible prefix consists of some complete buckets
and any subset of the next one. Put

    d = max over possible prefixes P of [r_M(P) − |B ∩ P|].

**Theorem.** We can arrange all labels on a path so that the greedy
basis of the [one-bit path relaxation](PORT_SHIFT.md) takes at most d
labels outside B, simultaneously in every compatible order. The layout
requires **zero additional price comparisons**. No rank-dominating
matroid relaxation of equal total rank can improve the worst-case d.

Indeed, on a prefix attaining d every such greedy answer already
contains at least d outsiders. The construction shows

    min over path layouts   max over compatible orders
        |greedy(path) − B|  =  d.

This can be very different from the error of B in M. On disjoint
parallel pairs in consecutive order, take B to contain the dearer
member of every pair. With the full order given, d = 1 even though
every choice in B is wrong. A fitted path can mask almost all those
errors. In particular measuring agreement with a fitted relaxation
does not validate a prediction.

## Consequences for the comparison problem

Suppose the true optimum G is known, even for a matroid with no
structural promises. For a budget D, use multiselection to learn
consecutive buckets of size at most 2D+1 and take B = G. At full
boundaries the deficit vanishes. Within a bucket the deficit is at
most the smaller of its winner and loser counts, by rank monotonicity
and unit increments. Hence d ≤ D. For 0 ≤ D < n this gives

    O(n (1 + log₂(n/(D+1))))

comparisons to choose a path missing at most D true winners. This
matches the [binary lower bound](PORT_SORTING.md) for D = o(n) even
with G supplied. The earlier [bucket shift](PORT_SHIFT.md) used the
specific representation. This argument applies to every matroid.

More generally let e = |G − B|. Relative to G the prefix counts of
B change by at most e. Thus d ≤ D+e and the fitted path misses at
most D+2e true winners. If given an arbitrary rank-sized prediction
with e errors in this one-sided convention, replace it by a closest
basis by unweighted search. Its distance from G is at most 2e by
the triangle inequality. The resulting bound is D+4e.

Consequently the general linear-comparison conjecture is equivalent
to finding in expected linear comparisons, on each input, a path
whose relaxed optimum misses at most n/96 true winners in expectation.
For sufficiency run the linear path solver and use [fresh prediction](../repair/PREDICT.md)
recursively. For necessity take G from the conjectured solver and
D = floor(n/96). More quantitatively, any sufficiently accurate
constant-error predictor can be converted into this restricted form
with linear overhead. The conversion alone does not supply a predictor.

## Only one fictitious order matters

Remove loops for now. They can be appended to the layout, since they
are excluded and change no rank. Write X = E − B. In each bucket list
the outsiders X first and then the members of B, with arbitrary public
orders within each type. Call this the test order.

It attains d. Adding outsiders can only increase the deficit and adding
members of B can only decrease it. For **every** matroid on these labels
this same order maximises the number of outsider wins among compatible
orders. Swapping an adjacent B,X to X,B weakly increases the outsider's
marginal by diminishing returns, changing no later marginal. Permutations
within one contiguous type preserve the total for that type. It therefore
suffices to build one path for the test order. No actual sorting within
buckets is needed.

## Build the tight sets backwards

Let r = |B|, and write b₁,...,bᵣ in test order. Let Uᵢ consist of the
first i of these. Write Pᵢ for the prefix just before bᵢ₊₁, with Pᵣ = E.
Thus Pᵢ includes all outsiders encountered while there were at most i
members of B. Define

    Aᵢ = Uᵢ ∪ X,     hᵢ = min(i+d, r_M(Aᵢ)).

We have r_M(Pᵢ) ≤ hᵢ. The hᵢ increase by zero or one per step.
Construct nested sets Qᵢ satisfying

    Pᵢ ⊆ Qᵢ ⊆ Aᵢ,     r_M(Qᵢ) = hᵢ,
    Qᵢ = Aᵢ whenever r_M(Aᵢ) ≤ i+d.

Start with Qᵣ = E. Going backwards, if the last condition applies at i
it also applies at i+1 by unit increments, so take all Aᵢ. Otherwise
consider C = Qᵢ₊₁ minus bᵢ₊₁. It contains Pᵢ and is contained in Aᵢ.
If the last condition applied at i+1, C is all Aᵢ. Otherwise the rank
of Qᵢ₊₁ is i+1+d. Either way C has rank at least i+d. Extend Pᵢ
inside C one rank at a time to hit hᵢ. The rule to take all Aᵢ
in the saturated case matters here.

## Convert the sets to one layout

Let s be the first index for which Pₛ contains at least d outsiders.
Let Z be the first d outsiders in test order. We have hₛ = s+d:
some Pⱼ attains d, necessarily j ≥ s, and r_M(Aᵢ)−i is nonincreasing.
This also handles d = 0 with s = 0.

Use this layout, with arbitrary orders inside the listed sets.

1. List Uₛ, then Qₛ minus (Uₛ ∪ Z), then Z.
2. For i from s+1 through r list the new outsiders in Qᵢ minus Qᵢ₋₁,
   then bᵢ.

So the Qᵢ for i ≥ s are layout prefixes. Define a set F by taking
Uₛ and Z, and taking each subsequent bᵢ exactly when hᵢ increases.
It has size r and exactly hᵢ labels in Qᵢ for i ≥ s.

**Feasibility.** Check the prefix and suffix rank quotas of the path.
A prefix ending inside Uₛ is independent. Through the next unselected
run its selected count stays s. While Z is added, deleting the
unlisted members of Z from Qₛ loses at most their number in rank,
as required. Subsequently the count is constant between consecutive
Qᵢ until the final bᵢ, where it equals the rank. For suffixes, until
the end of Z the remaining members of B alone witness enough rank:
only selected B labels, unselected outsiders and possibly some selected
outsiders have been passed. After Z all remaining selected labels lie
in B. Finally every coloop belongs to B, and for a coloop bᵢ both
arguments of the minimum defining hᵢ increase by one. So all coloops
are selected. By the [path characterisation](PORT_SHIFT.md#the-path-relaxation-is-a-chain-of-quotas)
F is a basis of the relaxation N.

**Blocking.** For each i ≥ s the test prefix Pᵢ contains all hᵢ selected
members of Qᵢ. Since r_N(Qᵢ) = hᵢ, these already span Qᵢ. For an
outsider y beyond Z, let i be the number of members of B before y.
Then i ≥ s, y belongs to Qᵢ, and all these selected members precede
y strictly. Hence greedy rejects y. There are only d other outsiders.
The universal lower bound proves equality in the test order. This
argument does not require the identities of all greedy winners to be F.

## Checks

[Lean](../../LinearMatroid/PortFit.lean) proves rank interpolation, the
backwards step and existence of the whole nested chain from the stated
rank bounds. The layout conversion, extremal order and comparison
analysis are written proofs. [Python](../../scripts/port_fit.py) constructs the
layout using a rank oracle. [The checker](../../scripts/check_port_fit.py) evaluates
the path by independent minimisation over the Boolean interface bits,
then checks the equality for all within-bucket permutations on 800
random binary instances (11,492 orders with the fixed seed).
