# When both half-sampling and weight cuts stall

Suppose we have several exact algorithms. We can indeed try them all.
Interleave their comparison trees round-robin, stopping at the first
answer. For a fixed input and fixed random tapes, the cost is at most
$k\min_i C_i$ for $k$ algorithms with comparison counts $C_i$.
Check for zero-cost completions first. Taking expectations gives at most
$k\min_i \mathbb E C_i$. This works for Las Vegas algorithms. Schedule
whole algorithms so the factor is paid once over the entire recursion.

The harder question is whether our list contains a fast algorithm on
every input. Here is a single family on which even adaptive switching
between two particular operations takes superlinear scan work. Changing
only the dependence between the sampling coins gives a way out.

## The example

Minimise in a strict order. There are $m$ pairs, with capacity $i$ on
the first $i$ pairs for each $i$. Both labels at each level are cheaper
than all labels at the next level. Greedy takes the cheaper partner at
every level. Complementing bases reverses the staircase since a basis
has size $m$ and the prefix upper bounds become suffix upper bounds.

Cutting between levels gives two staircases. In particular a median cut
for even $m$ gives two instances still exactly at half rank. A pivot
inside a level can break only one pair.

For a fair independent sample $S$, put $X_j=|S\cap E_j|-j$ where
$E_j$ contains the first $j$ pairs. Its nullity is exactly
$M_m=\max_{0\le j\le m} X_j$. Indeed, scanning by level and keeping
as many as possible makes the cumulative discard count the larger of
the previous count and the new excess. Every feasible subset must
discard at least that many.

By the [two filtering identities](SAMPLE_CUT.md), the expected number
of labels settled by the primal and reversed dual filters together is

$$
4\mathbb E M_m = (4m+2)\binom{2m}{m}4^{-m}-2=\Theta(\sqrt m).
$$

Each direction contributes twice expected nullity and their decisions
are disjoint. For the formula, the increments are $-1,0,1$ with
probabilities $1/4,1/2,1/4$. For integer $h>0$, reflect the path after
its first hit of $h$ to biject hits ending below $h$ with paths ending
above $h$. Summing the resulting tails gives
$\mathbb E M_m=\mathbb E|X_m|-\Pr(X_m>0)$.
Here $X_m$ is a centred binomial with $2m$ trials. Its mean absolute
value is $m\binom{2m}{m}4^{-m}$ by summing the positive half using
$(j-m)\binom{2m}{j}=m(\binom{2m-1}{j-1}-\binom{2m-1}{j})$.
At 32,768 labels we settle only about 287 on average.

## Adaptive switching with fresh scans

**Claim.** Starting with $n=2m_0$ labels, the following model requires
$\Omega(n\log n)$ expected scan work. At each step choose any live
subproblem and either operation, using the entire history.

* Cut by weight into two ranges, optionally settling one pivot between
  them. Restrict to the cheaper side and contract the cheaper prefix
  for the dearer side, including the pivot in that prefix if present.
  Grant perfect choices of cut.
* Apply one or both filters to the current minor. In each direction use
  fresh independent label coins of common probability at most one half
  conditional on the history. The directions may be coupled. Grant free
  sample solutions. Settle any subset of the directly certified labels,
  contracting winners and deleting losers. Keep one residual problem.

Charge the size of the active problem per scan. Even size minus one
suffices. Allow free settlement of any singleton left from a broken pair
according to the true optimum, and free removal of loops and coloops.
Allow exact solutions of constant-size leaves at linear charge.
The only progress carried forward is through these operations. In
particular we exclude reusing sample transcripts to classify additional
labels or avoid rescanning. This is a restricted lower bound on work.
It applies to comparisons when each scan spends that many comparisons.
A balanced pivot recursion matches the order of growth.

### What survives earlier decisions?

Write $m$ for the number of intact pairs in a current problem and $u$
for its remaining single labels. On the intact pairs, every basis of
the compressed $m$-level staircase can replace the original greedy
choices, holding all other choices fixed. Indeed, at each original
prefix the replacement contributes at most the number of intact levels
there, and preserves total size. It also preserves all earlier decisions.
To see locality, follow the replacement down the recursion. Deletions
and contractions of fixed decisions preserve it. At a cut, all changes
lie in one child and preserve its cardinality. The cheaper prefix still
has full rank within the replacement basis, so its restriction is a
basis and the remaining portion is a basis after contraction.

In particular there are no forced intact labels. By extension to bases,
the restriction to intact labels contains every independent set of the
compressed staircase. Taking complements gives the same conclusion for
the dual with levels reversed.

Let $d$ count intact pairs broken or removed by a step. For a half
sample, its nullity in the current problem is at most the nullity on
the compressed staircase plus the number of sampled singles. Thus

$$
\mathbb E[d\mid\text{history}] \le 4\mathbb E M_m + 2u .
$$

This counts all certified labels as an upper bound. Smaller probabilities
only shrink the spanning sets used for rejection in either direction,
by coupling with half samples. Reversing the increments shows that the
maximum has the law of the walk reflected at zero, updating by
$z\mapsto\max(0,z+X)$ for a fresh increment $X$. The conditional
second moment increases by at most $1/2$, so $\mathbb E M_m^2\le m$.
Consequently for every $t\ge0$ with $t^2\le m$ and $tu\le m$,

$$
t\mathbb E[d\mid\text{history}] \le 6m .
$$

A pivot satisfies this too since $d\le1$. The singles matter because
they may make filtering much stronger on the next round.

### Paying for those singles

Fix $k=\lfloor\log_4 m_0\rfloor$. Sum over live problems the potential

$$
\Phi(m,u)=\sum_{j=0}^{k-1}(m-2^j u-4^j)_+ .
$$

Initially this is at least $k m_0/2$. Suppose children have statistics
$(a,v),(b,w)$, padding with zeros. Then $a+b\ge m-d$ and
$v+w\le u+2d$. At scale $z=2^j$ with positive parent contribution,
dropping the children's truncations bounds loss by
$z^2+(1+2z)d$. Other scales cannot lose potential. Summing the two
geometric series up to the largest active $t$ gives at most
$2t^2+6td$ loss, with $t=0$ if none. This multiplier depends only on
the parent and satisfies both constraints above. Expected loss is at
most $38m$ per scan. Free removal of singles can only raise potential.
For bounded leaves the potential is at most a constant times leaf size
since only scales with $4^j<m$ contribute.

Sum conditional bounds up to a fixed step limit. For almost sure
termination the remaining potential tends to zero in expectation
since it is bounded by $km_0$. This proves the claim.

## Change which labels are sampled together

Choose exactly one representative $s_i$ per pair, independently across
pairs, with partner $t_i$. Every label still has probability one half.
Both the sample $S$ and its complement $T$ are bases, so $S$ is also
a dual basis. Both sample answers are free. **The same two filters now
settle all $m$ outsiders.** The sampled labels themselves remain
undecided by the filters since $S$ is independent and $T$ spans.
The own-coin independence behind the earlier expectation identity
fails here.

Here is a more general sufficient condition. In any matroid partitioned
into ordered pairs, suppose the first $i$ pairs have rank $i$ and
each member of pair $i$ raises the rank of the preceding pairs.
Then every transversal is a basis and all transversal prefixes span
the same flats. Binary representations $[I\mid A]$ with $A$ upper
unit triangular are examples, pairing corresponding columns.

Suppose only that $s_1<\cdots<s_m$ in weight order. The outsiders may
appear anywhere in any order. For $x=t_i$ put $P=\{s_j:j<i\}$.

* If $s_i<x$, the cheaper sample spans $x$ via $P\cup\{s_i\}$.
  The weak test fails.
* If $x<s_i$, even $(T-\{x\})\cup P$ does not span $x$, since
  earlier members of $T$ already span $P$ and $T$ is independent.
  The strong test succeeds.

In fact the cheaper partners give the whole optimum. At any weight
prefix containing exactly the first $i$ representatives, the rank equals $i$
plus the number of outsiders present from later levels. Earlier
outsiders are spanned and the remaining counted elements extend to
a transversal. Thus rank rises exactly at the first member of each
pair.

For a supplied pairing, checking representative order and comparing
partners takes at most $2m-1$ comparisons. An even more permissive
direct test takes the cheaper partners $l_i$, maintains their running
maximum and checks that every dearer partner $h_i$ exceeds all $l_j$
for $j<i$. Then each $h_i$ is spanned by cheaper choices through level
$i$. Fall back to any exact solver if the test fails. In the comparison
model one may search for a pairing by rank alone for free. Choosing
a pairing that works well for unknown weights remains a separate issue.

## Proof and test scope

[HybridStair.lean](../../LinearMatroid/HybridStair.lean) proves the reflected
walk moment bound, the scale inequalities and the conditional budget
for finite lists of equiprobable outcomes under explicit hypotheses.
[PairFilter.lean](../../LinearMatroid/PairFilter.lean) proves the individual
threshold certificate from the stated span and independence conditions.
The matroid reduction, exact expectation, passage to adaptive histories
and derivation from the paired rank condition above are written proofs.

[scripts/check_hybrid_stair.py](../../scripts/check_hybrid_stair.py) exhausts residual masks
and samples through six pairs. [scripts/check_pair_filter.py](../../scripts/check_pair_filter.py)
checks all binary unit triangular matrices of size four and all orders
respecting the representative order.

[When does a suitable pairing exist?](../projections/MATCHED_CUT.md) A unique perfect
matching characterises the two-basis splits admitting a sample order
that works for all outsider interleavings.
