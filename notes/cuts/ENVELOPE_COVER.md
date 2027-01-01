# Different orders on overlapping groups

One synthetic order can be too restrictive in the
[cut envelope](CUT_ENVELOPE.md) construction. We can use a family
of orders, chosen from a comparison transcript without learning any
new weights. We give a bound for every release, then an algorithm
which pays only linear expected volume even when there are
exponentially many overlapping groups.

## An interleaving theorem after comparisons

Let P be any partial order of known comparisons, including transitive
consequences. Fix a matroid, a basis B and a partition into blocks.
For each extension π of P and union J of blocks write kπ(J) for
the number of outsiders winning against rows in J when only rows
in J and outsiders outside J are free. Put

    K = max over π,J of kπ(J).

Use arbitrary unions of blocks as groups. A group is admissible if
some extension of P puts every outsider of the group ahead of every
**incomparable** row of the group in a different block. This is just
an acyclicity test after adding those arcs. Different groups may
require inconsistent extensions.

For example a group works if its rows form a chain in P. Process
nonrows of that chain whenever available (including every label
outside the chain), advancing the chain only when necessary. Before
taking a chain member every label not above it and not yet taken
could have been exhausted, since none of its predecessors needs
that chain member. The dual construction works for a chain of
outsiders.

Use a fractional exact cover by admissible groups, with nonnegative
rational coefficients λ_J summing to one at every block. Put
τ = Σ λ_J. Single blocks always work.

**Theorem.** If π and ρ extend P and agree inside each block, then for
every common release S the free winners satisfy

    |Gπ(S) minus Gρ(S)| ≤ 18 τ K.                               (1)

In particular, after learning the internal orders we can use **any**
compatible completion to predict every release. The prediction is a
basis of the appropriate minor. The bound is uniform even if S is
chosen after seeing the completions. At bounded block size learning
all internal orders takes linear comparisons.

Without learning the internal orders we can compile a distribution
over direct sums with basis B and the prescribed blocks. For each
fixed order and release the expected misses are at most 9 τ K.
The order and release in this last assertion must be fixed before
the model draw. Integral partitions give a deterministic model.

## Isolating a group

Write X = E minus B. For arbitrary J, solve the local problem on J
contracting B outside J and deleting X outside J. For a release S,
the local free answer H is the answer to releasing S ∩ J alone.
Then for every π

    |H minus Gπ(S)| ≤ kπ(J).                                    (2)

First restore all offered outsiders in S outside J. At most kπ(J)
of them win. Indeed removing internal outsiders preserves these
winners, releasing remaining rows of J preserves them, and offering
all other external outsiders cannot decrease the total external
count since the rank stays fixed and row winners can only disappear.
Thus at most that many members of H lose. Finally release the rows
of S outside J. Every surviving free winner persists, since the
greedy test has fewer forced predecessors. This proves (2) without
a representation or a restriction on block size. It is the one-sided
estimate behind [release context](RELEASE_CONTEXT.md).

Now use the group's chosen extension as synthetic order in its local
problem. This respects the [envelope promises](CUT_ENVELOPE.md) for
every extension of P. Each synthetic cut there has cost at most K.
Indeed the local cut is an original cross test on its row blocks
with some external outsiders omitted. Thus a fixed direct sum on
the group misses at most 8K local winners. It predicts exactly
|B ∩ S ∩ J| labels, of which at most 9K are false positives globally.

Independently for each block choose a containing group with probability
λ_J and use its model on the block. Linearity of expectation gives
at most 9 τ K false positives, equal to the number of misses because
the prediction always has the right size. For two orders agreeing
within blocks, the same model draw gives identical predictions.
The triangle inequality and averaging prove (1).

One can replace 9 τ K throughout the single-model estimate by

    Σ_J λ_J (kπ(J) + L_J),

where L_J is the actual certified local bill. For (1) add the two
corresponding estimates. Thus even a large τ can work when the
charges are small on average. All these bounds concern comparisons.
Enumerating extensions or solving the cover LP need not be fast.

## Why the freedom to use two orders matters

Take two families A and D of q disjoint parallel pairs each, one
row and one outsider per pair, and singleton blocks. In each family
all its rows are known before all its outsiders. There is no
information between families. Here K = 0. The two families give
an exact model by the theorem.

Yet any single synthetic order σ incurs a linear bill in the
previous envelope test, even allowing broken promises. For each i
consider pair i of A together with pair i of D. If either outsider
precedes its own row in σ, charge i to the synthetic maximum cut
(take all rows). Otherwise at least one row precedes the other
family's outsider, since the reverse of both comparisons would
create a cycle. Choose between the two real orders putting one
whole family first. One breaks at least half of these latter
promises, on disjoint label pairs. Thus the old L plus worst
exception count is at least q/2. This separates the two certificates
for the fixed B and blocks. The optimisation instance itself is easy.

## A linear-volume rule with unrelated references

For predicting just the full answer we can drop the common basis,
partition and admissibility requirement. Give each group J its own
basis B_J and set t_J = |B_J ∩ J|. Suppose a local solver predicts
t_J labels in J, with at most L_J expected false positives against
the isolated optimum on J. It may use an envelope, ordinary exact
selection, a laminar solver or another procedure. Use kπ,J(J) for
the external test with that group's reference.

Take any fractional exact cover of the **labels** by such groups.
For full optimum G of rank r and local predictions A_J, (2) gives

    Σ_J λ_J E |A_J △ (G ∩ J)|
       ≤ r + Σ_J λ_J (2 kπ,J(J) + 2 L_J − t_J) = Dπ.           (3)

Indeed the symmetric difference on J counts twice the false positives
plus |G ∩ J| minus t_J. Exact coverage cancels the unknown local
winner counts. In particular one can optimise the resulting linear
objective against a prior on extensions, or minimise a common upper
bound by including a constraint per extension. With a common basis
the signed size terms cancel r.

**Sampling.** Put W = Σ λ_J ≥ 1 for a nonempty ground set. Make
ceil(c W) independent draws with probabilities λ_J/W. Solve each
drawn group, assigning its guesses to labels not already assigned.
Use any guess for untouched labels. Each label is untouched with
probability at most exp(−c). Conditional on being touched its first
group has law λ_J over incident groups. Use fresh solver randomness.
The expected total group volume and error count are at most

    (c+1)n,             Dπ + n exp(−c),

respectively. This uses the [overlap sampling idea](../certificates/CAPPED_PIVOT.md)
with a rank-based bill instead of counting violations of individual
proposed comparisons. Unlike a draw for each label, the procedure
can afford to solve the entire group whenever it touches one.

Consequently it would suffice on every matroid to prepare such covers
in expected linear comparisons with linear expected local cost per
unit of sampled volume and E Dπ ≤ d n on each input for fixed
d < (5−√13)/8. Choose c large enough to absorb the untouched fraction
and invoke [ticket repair](../repair/REPLAY_LIMIT.md). We have no
proof of this universal preparation step.

[Lean](../../LinearMatroid/EnvelopeCover.lean) proves (3)'s finite
counting argument with multiplicities for cleared rational weights,
given the false-positive bounds. The isolation, combination and
sampling proofs are written. The [check](../../scripts/check_envelope_cover.py)
enumerates all releases for 120 sampled half-integral covers with
different references, on binary and Vámos instances.
