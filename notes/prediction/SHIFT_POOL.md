# Extra prescribed anchors still require nearly quadratic fixed pools

[Set maxima](FLAT_VOTES.md) also solve these anchor orders with arbitrary outsider weights, without identifying a direction.

Two disjoint bases A and X have size d. Let G be the greedy minimum
basis in a strict order. The task is to rule out at least one of

    |G − A| ≤ k,     |G − X| ≤ k.

Only m prescribed anchors Y in A are visible. Comparisons touching
Z = A − Y are forbidden. Before seeing weights choose a pool P in X.
All comparisons within Y ∪ P are then allowed, even adaptively.

**Theorem.** For every fixed ratio 0 < α < 1/2 and k/m tending to α,
there are binary matroids requiring m^{2−o(1)} outsiders for an exact
test. This includes m = 4k+1. There are even examples with m/k tending
to infinity. The lower bound applies to one-round comparison count too.

The [field upper bound](PROBE_POOL.md) is m² outsiders. The
[previous lower bound](ANCHOR_BARRIER.md) at m = 2k+1 gives a stronger
cubic one-round comparison bound there. Here we allow substantial slack.
[Adaptive inspection](SPAN_SLOTS.md) takes O(m log(m+1)) comparisons
on every matroid. On the promised orders below even O(m) suffice.

The point is that an anchor order can select one of almost m disjoint
sets of votes. A pool fixed in advance must be ready for every set.
We use the [translation construction](../lower-bounds/LATTICE_ROUNDS.md)
to produce these sets, but put a separate outsider on **each edge**
so the votes can be read simultaneously by two opposite greedy scans.

## A binary representation

Start with m ordered vertices. Include every loop aa in a directed
graph and otherwise only forward edges ab. These loops are graph edges,
not matroid loops. Write L for its unit upper triangular adjacency
matrix and X for its d edges. Let U and V have columns e_a and e_b
respectively for edge ab, so UVᵀ = L over the binary field.

Represent A by the identity, with the first m labels y_a forming Y.
Give X the square matrix W with first m rows U and, for every
nonloop ab, one extra row supported on ab and bb. These extra rows
are independent by their nonloop entries and vanish against Vᵀ.
Since WVᵀ stacks L above zero, W is invertible.

* In M/Z, the anchors are unit columns and every edge has column e_a.
* In M*/Z the anchors have columns Lᵀe_a and edges have columns e_b.
  Indeed the dual before contraction has representation [I | W^{−ᵀ}]
  by orthogonality in characteristic two. The first m rows of W^{−ᵀ}
  are L^{−ᵀ}V by the displayed product for W. Contract Z and multiply
  by Lᵀ. Thus an anchor is the sum of its outgoing destination vectors.

## One direction gives independent votes

Take a matching E of s edges between sources and destinations,
so no source or destination repeats. Require a row order in which
for each ab in E, a is the **last** predecessor of b. No induced
matching condition is needed.

Visit rows in that order. Within each row put y_a first, then all
outgoing edges, with the matching edge first among them. Pick any
F ⊆ E and swap each edge in F with its adjacent anchor. The only
weight comparisons depending on F are those individual pairs.

Place Z first. Greedy accepts Z, then selects the first element of
each parallel class. Hence G − A = F.

Place Z last instead. The complement of G is reverse greedy in the
dual (complementing a basis interchanges minimum and maximum).
It accepts Z first. In the remaining reverse scan an unflipped
anchor is spanned by its outgoing edges, which have all appeared.
A flipped anchor has a private coordinate b. The matching edge ab
has yet to appear, the other edges in this block avoid b, and no
later forward block touches b. Thus precisely |F| anchors win in
the dual. In the primal, |G − X| = m − |F|.

## Exact cutoff

Let g = m − 2k > 0 and suppose s ≥ m − k = k+g. If g matching
edges are missing from the pool, flip k other edges on both inputs.
Flip the g missing ones only on the second. Put Z first on the
first input and last on the second. Each input satisfies a different
promise, yet the entire visible order agrees. Thus the pool must
contain at least

    s − g + 1 ≥ k + 1

edges of E. A fixed comparison list must ask at least that many
of the actual adjacent pairs. For zero-error randomisation intersect
the probability-one correctness events for the finitely many inputs.

For p edge-disjoint directions E_i the requirements add. On just
these promised inputs the sum of the cutoffs suffices too. Inspect
that many pairs per direction and test whether more than k flips
are visible in total. Only the active direction contributes, and
at most g−1 of its flips are hidden.

## Many directions and cheap adaptive identification

For positive integers t,q and D ≥ 4 put C = 1+tq². Use a box of
integer points (x,z) starting at zero with t widths W = Dtq and
height H = DC. Include, besides the loops, each in-bounds translation

    (x,z) ↦ (x,z) + (v, C−‖v‖²),     v ∈ {1,…,q}^t.

Each direction gives a matching and all edges go forward in height.
At most a fraction tq/W + C/H = 2/D of sources are lost. Visit rows
by decreasing score 2v·x+z, breaking ties publicly. The increment
for shift u is C+‖v‖²−‖u−v‖², uniquely maximised at v and then
positive. Other predecessors therefore have strictly higher score.

There are p = q^t directions and m = W^t H anchors. Taking q = 2^t
and D = t for t large gives log₂ m = t² + O(t log t). Even with
k = ⌈2m/t⌉ the bound p(k+1) is m^{2−o(1)}.

For prescribed m and k/m tending to α choose constant D with
2/D < α. Take t = floor(√log₂ m) and the largest q whose box fits.
Here q grows faster than t (even q = floor(2^{t/2}) fits eventually).
Increasing q by one multiplies volume by at most (1+1/q)^{t+2}
= 1+o(1). Pad with isolated loop vertices at the end, losing only
o(m) more sources. Again log p = log m − O(t log t) and s ≥ m−k.

On these orders we can identify v by comparing anchors alone.
Compare the point (e_j,0) with (0,2h+1) to test v_j > h.
Binary search costs O(t log(q+1)) comparisons. Now inspect only
the active matching. This linear algorithm uses the order promise.

## Two-sided error on the same inputs

For s_i ≥ 0.9m and s_i ≥ m−k, the optimal expected fixed pool size
for error at most 1/3 on the constructed promise is

    Θ(p m² / (m + g²)).

The same holds for one-round comparisons. For the upper bound take
each pair independently with probability ρ = min(1, 16m/g²). The
number of observed flips has mean ρ|F| and variance at most ρm.
Threshold at ρm/2. If sampling is partial, Chebyshev gives error
at most 4m/(ρg²). Otherwise the test is exact.

For the lower bound fix a direction. Comparing no flips with all
flips forces a hit with probability at least 1/3 by using the same
random coins. This suffices when g ≥ m/4. Otherwise, for large m,
generate independent flips with either probability

    a = (k−4√m)/s_i,     b = (m−k+4√m)/s_i.

Both lie in [0.2,0.9]. Use the corresponding placement of Z.
In each case the promised tail fails with probability at most 1/64
by Chebyshev. Run the test also off promise, assigning an arbitrary
answer to undefined transcripts. Its two acceptance probabilities
must differ by at least 1/3 − 2/64.

Condition on the coins fixing the pool and all later decisions.
If h active pairs are available, the transcript is a function of
h independent bits. The relative entropy between the two bit laws
in natural units is at most h(b−a)²/[b(1−b)] by log x ≤ x−1.
Pinsker's inequality and averaging over coins bound the acceptance
gap by O(√(E h) (g+√m)/m). Thus E h = Ω(m²/(m+g²)).
The pool distribution is independent of direction, so sum over i.
For one round count only pairs actually asked.

In particular a gap O(√m) still costs nearly quadratic size with
constant error. For a constant fractional gap this family only forces
Θ(p), and the sampling upper bound applies only to the constructed
orders. The theorem does not constrain free choice of anchors or
general adaptive optimisation. Indeed d itself is of order pm.

## Checks

[Lean](../../LinearMatroid/ShiftPool.lean) proves the score implication,
private XOR obstruction, exact mask cutoff in both directions and
addition across masks. The representation, translation sizes and
probability argument above are on paper. The [checker](../../scripts/check_shift_pool.py)
runs primal greedy on both full completions, exhaustively over flip
sets in two small boxes and with sampled flips in two larger ones.
