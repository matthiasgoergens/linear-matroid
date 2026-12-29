# The cube lower bounds disappear with unrestricted adaptation

The [frontier cubes](../adaptive-tests/FRONTIER_CUBES.md) hide
independent competitions through many rounds. Yet **one randomised
comparison algorithm per matroid** costs O(n) on average on every
one of those input laws. This even works if we replace the binary
matroid by any matroid on the same labels. The algorithm is always
correct. The guarantee averages over its coins and the input draws.
For a single prior we can also fix the coins.

We prove a stronger statement with an adversary. Then we extract a
necessary condition for an unrestricted lower bound. All optimality
and cost claims use individual weight comparisons, strict orders
and free unweighted computation. The solver is nonconstructive.

## A dictionary of input laws

Fix n and write R ≥ 1 for the maximum, over all matroids on at
most n labels, of minimax expected comparisons per label, with a
minimum value of one. Write h(σ,π) for the fewest labels whose removal
leaves identical orders. Give each of finitely many reference laws
Q_z a prefix code of length ℓ_z in bits. Under each reference the
keys are functions of independent sources, each source used by at
most four keys. In particular independent vectors of at most four
keys work, with arbitrary dependence inside a vector.

For any matroid there is a single randomised exact solver with
mean comparison count c(π) on each order such that for every z

    E_{σ~Q_z} 2^F(σ) ≤ 2^(n+ℓ_z),
    F(σ) = max_π [c(π)/C − R h(σ,π)],                         (1)

with an absolute C. The exponent concerns the mean over the solver
coins. It gives no such tail for the realised running time.

**Proof.** First, [hidden tiers](HIDDEN_TIERS.md), equation (2),
can charge R instead of L(n+1) per exceptional label. Throughout
that proof use min(L(D),R) as the tier price, retaining the original
thresholds. This is nondecreasing and at least one. In the tier
where the cap reaches n+1 one can use minimax local solvers at rate
R even on the entire current instance. Below that tier the original
local bound applies. The stopping-line sum uses just these prices
and the replay test still uses D. Use fresh independent coins for
local solves and condition on the tape as before.

Consider any joint law of z, a clean order σ and a presented order π.
Let P_z be the conditional clean law. Use as hidden variable the
index and a canonical minimum deletion mask, costing at most
E ℓ_z + n bits. Use one stream on the complement with weight 1/4
and reference the restriction of Q_z. Its threshold is at most 64.
The mean divergence is at most

    E KL(P_z || Q_z) + n,

by data processing after conditioning on the mask, then the chain
rule charging at most n bits for revealing it. So some exact tree
has expected cost at most

    C (n + E ℓ_z + E KL(P_z || Q_z) + R E h(σ,π)).

To get the quantifiers right, play finite minimax against a choice
of z, a law P on its reference support and a map σ ↦ π. The payoff
is mean cost divided by C less n, code length, KL(P || Q_z) and
mean edit charge R E h. For every finite mixture of such challenges
the display gives payoff at most zero by convexity of divergence
at fixed z. Thus one mixed solver works against all challenges
by compactness of the finite tree simplex (suppress repeated tests).
Choose the worst edit separately at each σ and tilt Q_z by 2^F,
normalising to a probability law P. Substitution cancels E_P F
against the corresponding term in KL, giving (1).

## Four labels suffice

Describe the entire cube tree ignoring guards. At a node of
dimension d ≥ 1 specify either an ordered list of distinct coordinates
to fix for a lexicographic split or the terminal axis j. Include
three counts m,e,l for the number of live indices arriving and
the numbers moved early and late. For fixed description z use
**independent** choices per live index with probabilities e/m,
l/m and the remainder, using no moves at m=0. Use the specified
probabilities even when the realised counts disagree with the code.
Use independent uniform clocks for the terminal middle blocks.

For each terminal S omitting j put the four labels

    a_S, b_S, a_{S+j}, b_{S+j}

in one group. Draw all guard coins along both paths in advance
and include the middle clock. These independent group vectors
suffice. Each key selects its public position in an early or late
band or a terminal part, using its clock within the middle and
public tie breaks. Empty positions simply vanish. In particular
it costs nothing to tell the solver which levels caught which
indices, even for very many possible levels.

Allow an adversary to pick the splits, axes and counts adaptively
from the past. At each node allocate the specified counts uniformly
without replacement among live indices. Generate the leaf clocks
independently. For each fixed final description the resulting
**joint** mass of that description and any order is at most

    Q_z(order) · ∏_nodes (m+1)².                               (2)

Indeed the uniform allocation is the independent rule conditioned
on its counts. The probability of e early indices is at least
1/(m+1) since e is a mode of Bin(m,e/m) by the ratio of successive
masses. Given that count, apply the same argument to l among m−e,
with empty trials automatic. Multiply along a fixed traversal.
Adaptive decisions contribute factors at most one. Equivalently,
fix the adversary's coins and discard paths inconsistent with z.
This argument does not condition on future choices being made.

The tag, list length, coordinate list and counts use at most

    1 + (d+1) + d² + 3(d+1)

bits per node in preorder. The log loss in (2) adds at most
2(d+1). Together these fit in 16d². Refine multi-bit splits into
binary splits with zero charges at artificial nodes. For root
dimension D the total is at most 96·2^D = 48n, by reserving
16(d²+4d+6) at dimension d. Twice the preceding reserve pays
the current reserve and 16d². The code is self-delimiting given D.

Apply the common solver’s payoff bound to each conditional law
(the adversary can randomise the edit map). The mean conditional KL is at most the mean log loss
in (2) plus H(z), itself at most the mean code length. Thus the
cost is O(n + R E h) even with further arbitrary edits. Independent
guard probabilities in the original example are covered by drawing
the counts first. No value of the guard probabilities is needed.

## What a hard prior must avoid

On a record matroid of rate R > 1 let P be any minimax hard prior.
For 0 < b < 1/4 there is a set B with

    P(B) ≥ 1−4b,
    Q_z{σ : h(σ,B) ≤ bn/(2C)} ≤ 2^(n+ℓ_z−bnR/(2C))    for every z.

Take B where c(π) > bnR. Run for 2bnR comparisons (round down),
then fall back to an independent minimax solver. Off B the first
solver finishes by the cutoff with probability at least half by
Markov's inequality. Thus hardness gives

    1 ≤ 2b + 1 − P(outside B)/2.

Every order within the stated distance of B has F ≥ bnR/(2C).
Apply (1). For fixed small b and diverging records this gives
exponentially small mass in nR for all O(n)-bit references at
once. Even the adaptive cube generator has this property by (2)
and summing over its at most 2^(48n) descriptions.

The dictionary must be fixed before choosing B. One cannot
subsequently add point masses at arbitrary members for free.
The open step is to force overlap with such a dictionary, or
find another way of exploiting orders that avoid it.

[CubeDictionary.lean](../../LinearMatroid/CubeDictionary.lean)
checks the binary tree budget, per-node bit arithmetic and scalar
escape inequality. The distributional reduction, minimax and
information arguments are written proofs.
