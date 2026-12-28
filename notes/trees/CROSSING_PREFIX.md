# Crossing prefix bounds without a relaxation solver

The [scheduling identities](../heaps/QUOTA_FOREST.md) suggest using crossing
rows. Their quotas need not define a matroid, so a greedy basis of
the quota system might not even make sense. We can use the rows
directly. We need a genuine matroid M only for the target.

Use increasing strict priorities. Fix public trees on subsets of the
labels with total leaf count m. Rows are any of their nodes. Run
[tree comparisons](TREE_SPANS.md) at tolerance δ on each and predict
by the greedy basis of M in any linear extension Q of the transcript.
Cost is Oδ(m) comparisons, with free unweighted work.

**Theorem.** Take the true prefixes P ending at a greedy rejection y,
including y. Call a prefix paid if some nonnegative fractional cover
of it by rows costs exactly its rank, i.e.

    sum over S containing x of a(S) ≥ 1    for every x in P,
    sum over S of a(S) r(S) = r(P).

Coefficients may change completely between prefixes. The number of
missed winners is at most

    number of unpaid loser prefixes + δm.

No coverage is required on prefixes ending at winners. Trees can
overlap and coefficient witnesses are chosen in hindsight.

**Proof.** Write B for the greedy basis of the prefix just before y.
It has size r(P). Then

    |B| ≤ sum a(S) |B ∩ S| ≤ sum a(S) r(S) = |B|.

Every positive row is tight on B. In particular one through y was
already full before y. For each tree, [transfer](TREE_SPANS.md)
bounds the number of its covered labels promoted by Q by δ times
its size. Sum over the trees and charge the remaining false positives
to unpaid prefixes. The two bases have the same size.

A useful detail is that *any one* tight row through y suffices.
The cover need only establish that fact. In particular a union of
rows whose actual full times suffice can work even when many
prefixes have no tight cover. For example with two parallel pairs
a,a' and b,b' in order a,b,a',b', using just the first pair as
a local tree covers a' but cannot cover the whole prefix.

## Paying for shared defects once

The very same transcript works with **any quotient N of M** on the
same labels, chosen after seeing the true order. Write h = r(M)−r(N).
Count the original loser prefixes using N-ranks for both sides of
the cover test. The bound becomes

    h + number of unpaid prefixes + δm.

Indeed every original loser still loses in N, since spanning relations
persist. The proof applied to N bounds promotions of paid labels
in its Q-basis. This basis lies inside the M-basis for Q with just h
labels missing. No comparison in the tree procedure depends on N.
One may even choose a different quotient per tree and sum their
losses in place of h.

Here is a concrete way to use that freedom. Assign any subset of
the true losers to containing rows. At each used row S look only
at the earliest assigned y and put

    d(S) = r(S) − r({x in S cheaper than y}).

Extend that earlier set to span S by adding d(S) elements from S.
Contract the union A of all additions, retaining them as loops.
Every assigned loser is now covered by a full node of its own tree.
The bound is therefore

    unassigned losers + r(A) + δm.

This charges a row's deficit once however many losers use it.
Shared directions across rows cost only their joint rank. The
algorithm need never locate the assignments, extensions or quotient.

## Consequences and a limitation

For m ≤ Cn, an expected charge before δm of at most n/192 on every
prior suffices. Take δ = 1/(192C) for C ≥ 1. Finite minimax gives
the per-input prediction guarantee, and [repair](../repair/PREDICT.md) gives
exact expected linear comparisons when the condition holds throughout
the recursion. An initial linear comparison experiment may choose the
trees. An unrestricted collection of crossing rows may have very
large tree volume. No linear bound for that case follows here.

Even a single forest optimised for the prior cannot always make the
clipped scheduling cost small. Take t successive disjoint rank-three
binary copies on a,b,a+b,c,a+c. In each copy independently put either
triangle through a first with equal probability, then the other two
elements. The third and fifth arrivals in each copy are losers.

For **every** fixed laminar relaxation the expected number of loser
prefixes with positive rank gap is at least t/2. At the start of a
copy let K be all earlier copies and B a true basis of K. Contract B
in the relaxation and restrict to this copy. This is a laminar
relaxation of the copy, since every independent set here extends B
in the original direct sum. If the prefix K plus a triangle was
exact, that triangle has rank two in the local relaxation by rank
monotonicity on B plus the triangle. Preserving a triangle requires
it as a node. A violated quota contains the triangle, and extending
it by any other label raises its rank. The two triangles cross, so
at most one of the two prefixes is exact. Conversely copy caps and
one triangle per copy attain t/2. Thus D = n/10 even for forests.
Two trees suffice to make the crossing cover cost zero, using the
earlier copy caps and the current triangle or full copy.

This refutes the uniform small-D hypothesis before any comparisons.
It leaves the adaptive version open. The example itself can be solved
immediately by comparing within copies.

[PrefixCovers.lean](../../LinearMatroid/PrefixCovers.lean) checks the
double count and the full-row deduction given the independence
bounds on B, with rational coefficients cleared to repeated rows.
[TreeSpans.lean](../../LinearMatroid/TreeSpans.lean) checks the rank
transfer. The quotient, minimax and example arguments are written.
