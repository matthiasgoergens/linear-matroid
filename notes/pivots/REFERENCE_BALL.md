# A whole neighbourhood of poor reference bases

Can we rescue [sparse deletion](../certificates/SPARSE_DELETION.md) by changing a few
coordinates before looking for a good majority margin? Here is a
limitation that persists for a linear number of changes.

**Theorem.** Every nonempty m-element matroid optimisation problem
reduces to one on 4m labels of rank 2m with a supplied basis B whose
complement is also a basis. For any reference B' at distance
t = |B ∖ B'| < m, form the graph of improving single exchanges at B'.
Write L for the number of vertices removed and call 2m − L the margin.

* If at most 4mK edges remain, the margin is at most 2t + 4K.
* If every remaining outsider has degree at most k, the margin is at
  most 2t + k. The same holds with the sides exchanged.

This holds simultaneously for all these choices, even given the order
for free. In particular, a fixed positive fraction of the rank in
margin at constant residual degree requires moving a linear distance
from B. The same conclusion holds for the reversed dual at the
complementary reference, since this transposes the improving graph.

## Construction

Use the [paired extension](PAIR_ENVELOPE.md) with all singleton blocks.
Start with an arbitrary basis of the original problem. Give its members
parallel mates and the other labels series mates. The new matroid N
has rank m and splits into bases R and C. Take the original basis and
the series mates for R, and all remaining labels for C. Each side
meets every series block once and represents every original basis
element once. This works also for loops and coloops. Put series mates
before the real input and parallel mates after it.

Now [freely coextend and then freely extend](../lower-bounds/SHUFFLE_BARRIER.md) by
sets D and S respectively, each of size m. The rank is

    ρ(X) = min(2m, |X|, m + r_N(X ∩ (R ∪ C)) + |X ∩ S|).

Put D first, then the whole ordered instance of N, then S. Contracting
D and deleting S recovers N. Thus the real labels of the final greedy
answer recover the original optimum and only comparisons between real
labels need an oracle. The connectivity bound in the linked note gives
ρ(X)+ρ(Xᶜ)−2m ≥ min(m, |X|, |Xᶜ|).

Choose B = R ∪ S. Its complement C ∪ D is a basis by the rank formula.
**Every** 2m-set within distance m of B is a basis. Its retained
members of R are independent in N and together with the retained
members of S number at least m. Hence from B' even arbitrary batches
of up to m−t swaps are legal. In particular the unweighted exchange
graph is complete bipartite.

## Counting the unavoidable edges

Ignore all 2t labels that changed sides. Among surviving unchanged
labels let a,b,c,d count R,D,S,C respectively. Then

    4m ≤ L + 2t + a+b+c+d.

All D beat all R and S, and all C beat all S. We may ignore every
exchange whose direction depends on the original input.

There are at least ab+cd edges. Since (m−a)(m−b) ≥ 0 and similarly
for c,d, this is at least m(a+b+c+d−2m). Substitution proves the
first bound.

For the second, if b is positive then a+c ≤ k. Otherwise, if d is
positive then c ≤ k. If both vanish there are at most 2m survivors
among the unchanged labels. In every case a+b+c+d ≤ 2m+k. The same
pattern holds on transposing and relabelling the two sides
(swap R with C and S with D).

## What remains possible

The theorem limits a score, even maximised over all nearby references.
It leaves the algorithm free to recognise D and S in this construction
and jump directly to D ∪ R at distance m. In fact each D label wins
and each S label loses. Certifying these labels and recursing leaves
the original problem intact. This is why a poor score here gives no
comparison lower bound. Nor does the construction preserve binarity.

[Lean](../../LinearMatroid/ReferenceBall.lean) checks the rank implication
for a further batch of swaps and both counting bounds from the
retained counts and forced edges. The matroid construction and
translation into those hypotheses are written proofs.
